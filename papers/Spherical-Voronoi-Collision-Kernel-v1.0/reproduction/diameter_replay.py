#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
D26-C20-INDEPENDENT-DMAX-K9-CERTIFICATION-001
10-EXACT-CELL-ENUMERATOR.py

PHASE A, METHOD 1: exact algebraic enumeration / certification.

Reconstructs, from PACKET-173's literal carrier definition alone, the 26
spherical Voronoi cells of Q = {-1,0,1}^3 \ {0}, and certifies their geodesic
diameters exactly.

Every incidence, maximality and ordering decision is taken in exact
arithmetic in K = Q(sqrt2,sqrt3) on the Q-basis (1,sqrt2,sqrt3,sqrt6).
Signs are decided by refining rigorous rational intervals for sqrt2, sqrt3,
sqrt6 until the sign is fixed: exact and terminating because
1, sqrt2, sqrt3, sqrt6 are Q-linearly independent.  Floating point appears
ONLY in the 'dec' display column and never drives a decision.

No data from the historical C20-G1 report, from REPORT-174, or from any claim
registry is an input.  The only geometric input is PACKET-173's
'source_definition':

    Q = {-1,0,1}^3 \{0};  u(q) = q/||q||;  F/E/C = support count 1/2/3.
"""

import itertools
import json
import math
import sys
from fractions import Fraction as Fr
from math import isqrt, sqrt

# ==========================================================================
# 1.  Exact arithmetic in K = Q(sqrt2, sqrt3)
# ==========================================================================
# basis index: 0 -> 1, 1 -> sqrt2, 2 -> sqrt3, 3 -> sqrt6
_P = {}


def _pair(i, j, terms):
    _P[(i, j)] = terms
    _P[(j, i)] = terms


_pair(0, 0, ((0, 1),))
_pair(0, 1, ((1, 1),))
_pair(0, 2, ((2, 1),))
_pair(0, 3, ((3, 1),))
_pair(1, 1, ((0, 2),))
_pair(2, 2, ((0, 3),))
_pair(3, 3, ((0, 6),))
_pair(1, 2, ((3, 1),))
_pair(1, 3, ((2, 2),))
_pair(2, 3, ((1, 3),))


def _sqrt_bracket(n, prec):
    scale = 10 ** prec
    r = isqrt(n * scale * scale)
    return Fr(r, scale), Fr(r + 1, scale)


class Q23(object):
    """a + b*sqrt2 + c*sqrt3 + d*sqrt6,  a,b,c,d in Q."""

    __slots__ = ("t",)

    def __init__(self, a=0, b=0, c=0, d=0):
        self.t = (Fr(a), Fr(b), Fr(c), Fr(d))

    @staticmethod
    def unit(i):
        o = [Fr(0)] * 4
        o[i] = Fr(1)
        return Q23(*o)

    def __add__(self, o):
        o = _co(o)
        return Q23(*[x + y for x, y in zip(self.t, o.t)])

    def __radd__(self, o):
        return _co(o) + self

    def __neg__(self):
        return Q23(*[-x for x in self.t])

    def __sub__(self, o):
        return self + (-_co(o))

    def __rsub__(self, o):
        return _co(o) + (-self)

    def __mul__(self, o):
        o = _co(o)
        out = [Fr(0)] * 4
        for i in range(4):
            ci = self.t[i]
            if ci == 0:
                continue
            for j in range(4):
                cj = o.t[j]
                if cj == 0:
                    continue
                for (k, co) in _P[(i, j)]:
                    out[k] += ci * cj * co
        return Q23(*out)

    def __rmul__(self, o):
        return _co(o) * self

    def is_zero(self):
        return (self.t[0] == 0 and self.t[1] == 0
                and self.t[2] == 0 and self.t[3] == 0)

    def inv(self):
        if self.is_zero():
            raise ZeroDivisionError
        m = [[Fr(0)] * 4 for _ in range(4)]
        for j in range(4):
            col = self * Q23.unit(j)
            for i in range(4):
                m[i][j] = col.t[i]
        aug = [m[i][:] + [Fr(1) if i == 0 else Fr(0)] for i in range(4)]
        for c in range(4):
            piv = None
            for r in range(c, 4):
                if aug[r][c] != 0:
                    piv = r
                    break
            if piv is None:
                raise ZeroDivisionError
            aug[c], aug[piv] = aug[piv], aug[c]
            pv = aug[c][c]
            aug[c] = [x / pv for x in aug[c]]
            for r in range(4):
                if r != c and aug[r][c] != 0:
                    f = aug[r][c]
                    aug[r] = [x - f * y for x, y in zip(aug[r], aug[c])]
        return Q23(*[aug[i][4] for i in range(4)])

    def __truediv__(self, o):
        return self * _co(o).inv()

    def __rtruediv__(self, o):
        return _co(o) * self.inv()

    def __eq__(self, o):
        return o is not None and self.t == _co(o).t

    def __ne__(self, o):
        return not self.__eq__(o)

    def __hash__(self):
        return hash(self.t)

    def sign(self):
        """Exact sign by rational-interval refinement (terminating)."""
        a, b, c, d = self.t
        if a == 0 and b == 0 and c == 0 and d == 0:
            return 0
        prec = 12
        while True:
            l2, h2 = _sqrt_bracket(2, prec)
            l3, h3 = _sqrt_bracket(3, prec)
            l6, h6 = l2 * l3, h2 * h3
            lo, hi = a, a
            for coef, l, h in ((b, l2, h2), (c, l3, h3), (d, l6, h6)):
                if coef >= 0:
                    lo += coef * l
                    hi += coef * h
                else:
                    lo += coef * h
                    hi += coef * l
            if lo > 0:
                return 1
            if hi < 0:
                return -1
            if prec > 4000:
                raise RuntimeError("undecided sign %r" % (self.t,))
            prec *= 2

    def dec(self):
        a, b, c, d = self.t
        return (float(a) + float(b) * sqrt(2.0) + float(c) * sqrt(3.0)
                + float(d) * sqrt(6.0))

    def __repr__(self):
        return "Q23%s" % (self.t,)


def _co(x):
    if isinstance(x, Q23):
        return x
    if isinstance(x, (int, Fr)):
        return Q23(x)
    raise TypeError(type(x))


ZERO = Q23(0)
ONE = Q23(1)
A = Q23(-1, 1, 0, 0)     # a = sqrt2 - 1
CC = Q23(0, -1, 1, 0)    # c = sqrt3 - sqrt2
D = ONE + A * A + CC * CC

# ==========================================================================
# 2.  Vector helpers
# ==========================================================================


def vadd(u, v):
    return (u[0] + v[0], u[1] + v[1], u[2] + v[2])


def vsub(u, v):
    return (u[0] - v[0], u[1] - v[1], u[2] - v[2])


def vsmul(s, u):
    s = _co(s)
    return (s * u[0], s * u[1], s * u[2])


def vdot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def vcross(u, v):
    return (u[1] * v[2] - u[2] * v[1],
            u[2] * v[0] - u[0] * v[2],
            u[0] * v[1] - u[1] * v[0])


def vis_zero(u):
    return u[0].is_zero() and u[1].is_zero() and u[2].is_zero()


def positive_multiple(r, s):
    """True iff s = lam * r with lam > 0 (exact)."""
    for i in range(3):
        if not r[i].is_zero():
            lam = s[i] / r[i]
            if lam.sign() <= 0:
                return False
            return (s[0] == lam * r[0] and s[1] == lam * r[1]
                    and s[2] == lam * r[2])
    return False


def canonical_ray(r):
    """Scale r so that its first nonzero coordinate equals 1 (exact)."""
    for i in range(3):
        if not r[i].is_zero():
            lam = r[i].inv()
            return (lam * r[0], lam * r[1], lam * r[2])
    raise ValueError("zero ray")


def rank_of(vecs):
    m = [[v[0], v[1], v[2]] for v in vecs]
    rows = len(m)
    rank = 0
    for c in range(3):
        piv = None
        for r in range(rank, rows):
            if not m[r][c].is_zero():
                piv = r
                break
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        pv = m[rank][c]
        m[rank] = [x / pv for x in m[rank]]
        for r in range(rows):
            if r != rank and not m[r][c].is_zero():
                f = m[r][c]
                m[r] = [x - f * y for x, y in zip(m[r], m[rank])]
        rank += 1
        if rank == 3:
            break
    return rank


# ==========================================================================
# 3.  Phase A0 - carrier and families (PACKET-173 literal order)
# ==========================================================================
RAW_ORDER = [
    (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1),
    (1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0),
    (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
    (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1),
    (1, 1, 1), (1, 1, -1), (1, -1, 1), (1, -1, -1),
    (-1, 1, 1), (-1, 1, -1), (-1, -1, 1), (-1, -1, -1),
]


def build_carrier():
    s2h = Q23(0, Fr(1, 2), 0, 0)     # 1/sqrt2
    s3t = Q23(0, 0, Fr(1, 3), 0)     # 1/sqrt3
    pts = []
    cnt = {"F": 0, "E": 0, "C": 0}
    for q in RAW_ORDER:
        sup = sum(1 for x in q if x != 0)
        fam = {1: "F", 2: "E", 3: "C"}[sup]
        cnt[fam] += 1
        s = {1: ONE, 2: s2h, 3: s3t}[sup]
        pts.append({"id": fam + str(cnt[fam]), "fam": fam, "raw": q,
                    "u": (s * q[0], s * q[1], s * q[2])})
    return pts


# ==========================================================================
# 4.  Phase A1 - exact Voronoi cells from max-dot inequalities
# ==========================================================================


def constraints_of(pts, i):
    ui = pts[i]["u"]
    return [(vsub(ui, pts[j]["u"]), j) for j in range(len(pts)) if j != i]


def feasible(r, cons):
    for (a, _j) in cons:
        if vdot(a, r).sign() < 0:
            return False
    return True


def active(r, cons):
    return [k for k, (a, _j) in enumerate(cons) if vdot(a, r).is_zero()]


def extreme_rays(cons):
    """All extreme rays of {x : a_k.x >= 0}.

    A ray of that cone is extreme iff its minimal face has dimension 1, i.e.
    iff the active constraints there have rank 2 in R^3.  Every such ray is
    the span of a_k x a_l for two active independent constraints, so
    enumerating all constraint pairs is exhaustive.
    """
    rays, n = [], len(cons)
    for k in range(n):
        for l in range(k + 1, n):
            r0 = vcross(cons[k][0], cons[l][0])
            if vis_zero(r0):
                continue
            # BOTH orientations of the intersection line must be tested
            for r in (r0, vsmul(-1, r0)):
                if not feasible(r, cons):
                    continue
                if rank_of([cons[m][0] for m in active(r, cons)]) != 2:
                    continue
                if any(positive_multiple(s, r) for s in rays):
                    continue
                rays.append(r)
    return rays


def build_cells(pts):
    cells = []
    for i in range(len(pts)):
        cons = constraints_of(pts, i)
        rays = extreme_rays(cons)
        facets = []
        for k, (a, j) in enumerate(cons):
            on = [t for t, r in enumerate(rays) if vdot(a, r).is_zero()]
            if len(on) >= 2:
                facets.append({"j": j, "pair": on})
        cells.append({"cons": cons, "rays": rays, "facets": facets})
    return cells


# ==========================================================================
# 5.  Exact cosine comparisons (all relevant cosines provably positive)
# ==========================================================================


def cos_num_den(r, s):
    """cos(angle(r,s)) = num / sqrt(den),  num = r.s (>0), den=(r.r)(s.s)>0."""
    return vdot(r, s), vdot(r, r) * vdot(s, s)


def cos_lt(n1, d1, n2, d2):
    assert n1.sign() > 0 and n2.sign() > 0
    return (n1 * n1 * d2 - n2 * n2 * d1).sign() < 0


def cos_eq(n1, d1, n2, d2):
    assert n1.sign() > 0 and n2.sign() > 0
    return (n1 * n1 * d2 - n2 * n2 * d1).is_zero()


def ratio_lt(n1, d1, n2, d2):
    """n1/d1 < n2/d2 with d1,d2 > 0 (exact)."""
    return (n1 * d2 - n2 * d1).sign() < 0


# ==========================================================================
# 6.  Lemma B  (a priori radius bound)
#     exact min of  f(x) = (x.u)^2 / (x.x)  over the cone C = cell
#     - 3D interior critical points of f are maxima only (u parallel x => f=1)
#     - so the minimum lies on a 2D face or an extreme ray
#     - f restricted to a face spanned by rk, rl is a 1D rational function of s
#       whose derivative numerator is LINEAR in s  => exact closed form
# ==========================================================================


def face_min_f(rk, rl, u):
    """Exact min over s in [0,1] of (x.u)^2/(x.x), x = rk + s*(rl - rk).
    Returns (num, den) with value = num/den, den > 0."""
    d = vsub(rl, rk)
    Aa, Bb = vdot(rk, u), vdot(d, u)
    Cc, Dd, Ee = vdot(rk, rk), vdot(rk, d), vdot(d, d)
    cands = [Fr(0), Fr(1)]
    if not Bb.is_zero():                      # x.u = 0  => f = 0
        s0 = -Aa / Bb
        if s0.sign() > 0 and (ONE - s0).sign() > 0:
            cands.append(s0)
    denom = Bb * Dd - Aa * Ee
    if not denom.is_zero():
        s1 = (Aa * Dd - Bb * Cc) / denom
        if s1.sign() > 0 and (ONE - s1).sign() > 0:
            cands.append(s1)
    best = None
    for s in cands:
        s = _co(s)
        num = (Aa + Bb * s) * (Aa + Bb * s)
        den = Cc + Dd * 2 * s + Ee * s * s
        assert den.sign() > 0
        if best is None or ratio_lt(num, den, best[0], best[1]):
            best = (num, den)
    return best


def cell_min_f(cell, u):
    best = None
    for r in cell["rays"]:
        num, den = vdot(r, u), vdot(r, r)
        num = num * num
        assert den.sign() > 0
        if best is None or ratio_lt(num, den, best[0], best[1]):
            best = (num, den)
    for fc in cell["facets"]:
        k, l = fc["pair"]
        cand = face_min_f(cell["rays"][k], cell["rays"][l], u)
        if ratio_lt(cand[0], cand[1], best[0], best[1]):
            best = cand
    return best


# ==========================================================================
# 7.  Main
# ==========================================================================
L = []
J = {}


def say(s=""):
    L.append(s)


def main():
    pts = build_carrier()
    n = len(pts)
    fam = [p["fam"] for p in pts]
    ids = [p["id"] for p in pts]

    say("=" * 78)
    say("10-EXACT-CELL-ENUMERATOR   Phase A method 1: exact Q(sqrt2,sqrt3)")
    say("=" * 78)
    say("A0  carrier from PACKET-173 source_definition Q={-1,0,1}^3\\{0}")
    say("    |Q|=%d   F=%d E=%d C=%d   (each u(q) verified u.u=1 exactly)"
        % (n, fam.count("F"), fam.count("E"), fam.count("C")))
    for p in pts:
        assert (vdot(p["u"], p["u"]) - ONE).is_zero()
    for p in pts:
        opp = tuple(-x for x in p["raw"])
        assert opp in RAW_ORDER
    say("    antipodal closure q -> -q verified on all 26 points")

    # ---------------- A1 ------------------------------------------------
    say("")
    say("A1  exact chamber cells from max-dot inequalities (bisectors)")
    cells = build_cells(pts)
    nv = [len(c["rays"]) for c in cells]
    nf = [len(c["facets"]) for c in cells]
    for f in ("F", "E", "C"):
        idx = [i for i in range(n) if fam[i] == f]
        say("    family %s (%2d cells): |verts|=%s  |facets|=%s  redundant=%s"
            % (f, len(idx), sorted(set(nv[i] for i in idx)),
               sorted(set(nf[i] for i in idx)),
               sorted(set(len(cells[i]["cons"]) - nf[i] for i in idx))))
        assert len(set(nv[i] for i in idx)) == 1
        assert len(set(nf[i] for i in idx)) == 1
        assert nv[idx[0]] == nf[idx[0]]

    # global tiling vertex set
    uniq, inc = [], []

    def find(lst, r):
        for k, s in enumerate(lst):
            if positive_multiple(s, r):
                return k
        return None

    for i in range(n):
        for r in cells[i]["rays"]:
            k = find(uniq, r)
            if k is None:
                uniq.append(r)
                inc.append([i])
            else:
                inc[k].append(i)
    ecount = sum(nf) // 2
    say("    tiling: V=%d  E=%d  F=%d  ->  V-E+F = %d"
        % (len(uniq), ecount, n, len(uniq) - ecount + n))
    assert (len(uniq), ecount) == (48, 72)
    assert len(uniq) - ecount + n == 2
    per = {}
    for k in range(len(uniq)):
        per[len(inc[k])] = per.get(len(inc[k]), 0) + 1
    say("    cells meeting at each tiling vertex: %s" % (per,))
    assert per == {3: 48}
    for k in range(len(uniq)):
        assert len(set(fam[i] for i in inc[k])) == 3
    say("    every tiling vertex joins exactly one F, one E and one C cell")
    say("    face sides: F=8 (octagon) x6, E=4 (quadrilateral) x12, "
        "C=6 (hexagon) x8")
    say("    => combinatorial type = truncated cuboctahedron incidence graph")

    # ---- uniform vertex certificate: signed permutations of (1, a, c) ---
    canon = []
    for perm in itertools.permutations(range(3)):
        for sgn in itertools.product((1, -1), repeat=3):
            v = [ZERO, ZERO, ZERO]
            vals = (ONE, A, CC)
            for pos in range(3):
                v[perm[pos]] = Q23(sgn[pos]) * vals[pos]
            canon.append(tuple(v))
    assert len(canon) == 48
    hits = []
    for r in uniq:
        m = [w for w in canon if positive_multiple(w, r)]
        assert len(m) == 1, ("vertex not a signed permutation", r)
        hits.append(canon.index(m[0]))
    assert len(set(hits)) == 48
    say("    CERTIFICATE: the 48 tiling vertices are exactly the 48 signed")
    say("    permutations of (1, a, c), a=sqrt2-1, c=sqrt3-sqrt2  [exact PASS]")
    for f in ("F", "E", "C"):
        i0 = [i for i in range(n) if fam[i] == f][0]
        rep = [canon[hits[find(uniq, r)]] for r in cells[i0]["rays"]]
        say("    representative %-3s vertices, exact canonical rays "
            "(first nonzero coord = 1):" % pts[i0]["id"])
        for r in cells[i0]["rays"]:
            c = canonical_ray(r)
            say("        (%s, %s, %s)" % (_fmt(c[0]), _fmt(c[1]), _fmt(c[2])))

    # ---------------- symmetry coverage -------------------------------
    say("")
    say("A1b symmetry coverage, octahedral group O_h (order 48)")
    group = [(p, s) for p in itertools.permutations(range(3))
             for s in itertools.product((1, -1), repeat=3)]
    assert len(group) == 48
    for f in ("F", "E", "C"):
        idx = [i for i in range(n) if fam[i] == f]
        rep = idx[0]
        reached = set()
        for (perm, sgn) in group:
            gi = tuple(pts[rep]["u"][perm[t]] * sgn[t] for t in range(3))
            for k in idx:
                if all((gi[t] - pts[k]["u"][t]).is_zero() for t in range(3)):
                    reached.add(k)
        say("    %s: representative %s reaches %d/%d cells"
            % (f, pts[rep]["id"], len(reached), len(idx)))
        assert len(reached) == len(idx)
    say("    Voronoi construction is O_h-equivariant; O_h is transitive on")
    say("    each family => ONE representative per class is COMPLETE.")

    # ---------------- Lemma B : radius bound --------------------------
    say("")
    say("A2-pre  Lemma B: exact min of f(x)=(x.u_T)^2/|x|^2 over each cell")
    say("        (explicit cell descriptions give x.u_T > 0 off the origin,")
    say("         so grad f = 0 forces x || u_T, i.e. f = 1 = maximum;")
    say("         hence the minimum is attained on a face or an extreme ray)")
    worst = None
    for i in range(n):
        got = cell_min_f(cells[i], pts[i]["u"])
        if worst is None or ratio_lt(got[0], got[1], worst[1][0], worst[1][1]):
            worst = (i, got)
    num, den = worst[1]
    LB_num, LB_den = num, den
    say("        global min over all 26 cells: f = %.15f at %s"
        % (num.dec() / den.dec(), pts[worst[0]]["id"]))
    invD = ONE / D
    ok = []
    for i in range(n):
        got = cell_min_f(cells[i], pts[i]["u"])
        assert not ratio_lt(got[0], got[1], invD, ONE), (
            "radius bound violated at %s" % pts[i]["id"])
        ok.append((got[0] - invD * got[1]).is_zero())
    say("        exact test  f >= 1/D  on all 26 cells : PASS")
    say("        equality f = 1/D on all 26 cells     : %s"
        % ("PASS" if all(ok) else "FAIL"))
    assert all(ok)
    rad = math.acos(1.0 / sqrt(D.dec()))
    say("        => every cell has angular radius exactly arccos(1/sqrt(D))")
    say("           = %.9f deg" % (math.degrees(rad),))
    say("        => diameter <= %.9f deg < 90 deg : Lemma A hypothesis holds"
        % (math.degrees(2 * rad),))

    # ---------------- vertex-pair diameters ---------------------------
    say("")
    say("A2/A3  exhaustive vertex-pair extremes (exact)")
    say("       a=sqrt2-1  c=sqrt3-sqrt2  D=1+a^2+c^2")
    assert (D - Q23(9, -2, 0, -2)).is_zero()
    say("       D == 9-2sqrt2-2sqrt6 exactly : PASS")
    dia, det = {}, {}
    for f in ("F", "E", "C"):
        idx = [i for i in range(n) if fam[i] == f]
        rep = idx[0]
        rays = cells[rep]["rays"]
        best, pairs = None, []
        allp = []
        for x in range(len(rays)):
            for y in range(x + 1, len(rays)):
                num, den = cos_num_den(rays[x], rays[y])
                assert num.sign() > 0
                allp.append((num, den))
                if best is None or cos_lt(num, den, best[0], best[1]):
                    best, pairs = (num, den), [(x, y)]
                elif cos_eq(num, den, best[0], best[1]):
                    pairs.append((x, y))
        dia[f] = best
        runner = None
        for (num, den) in allp:
            if cos_eq(num, den, best[0], best[1]):
                continue
            if runner is None or cos_lt(num, den, runner[0], runner[1]):
                runner = (num, den)
        bnum, bden = best
        say("       %s (rep %s, %d verts): max angle = arccos(%.15f) = "
            "%.9f deg" % (f, pts[rep]["id"], len(rays),
                          bnum.dec() / sqrt(bden.dec()),
                          math.degrees(math.acos(bnum.dec() / sqrt(bden.dec())))))
        say("           attaining vertex-pair indices %s ; runner-up cos "
            "= %.15f (strictly larger)" % (pairs,
                                          runner[0].dec() / sqrt(runner[1].dec())))
        det[f] = {"rep": pts[rep]["id"], "rep_i": rep, "nv": len(rays),
                  "pairs": pairs,
                  "runner_cos": runner[0].dec() / sqrt(runner[1].dec())}

    # exact closed forms
    k9n = ONE - A * A - CC * CC
    k7n = A * A + CC * 2
    say("")
    say("A3b closed forms (independent of any historical derivation)")
    say("       1-a^2-c^2 = %.15f      a^2+2c = %.15f      D = %.15f"
        % (k9n.dec(), k7n.dec(), D.dec()))
    oF = cos_eq(dia["F"][0], dia["F"][1], k9n, D * D)
    oE = cos_eq(dia["E"][0], dia["E"][1], k9n, D * D)
    oC = cos_eq(dia["C"][0], dia["C"][1], k7n, D * D)
    say("       cos d_F == (1-a^2-c^2)/D : %s" % ("PASS" if oF else "FAIL"))
    say("       cos d_E == (1-a^2-c^2)/D : %s" % ("PASS" if oE else "FAIL"))
    say("       cos d_C == (a^2+2c)/D     : %s" % ("PASS" if oC else "FAIL"))
    assert oF and oE and oC
    say("       a^2+2a-1 = 0  (a=sqrt2-1) : %s"
        % ("PASS" if (A * A + A * 2 - ONE).is_zero() else "FAIL"))
    assert (A * A + A * 2 - ONE).is_zero()
    say("       2a-c^2 = 1-a^2-c^2       : %s"
        % ("PASS" if (A * 2 - CC * CC - k9n).is_zero() else "FAIL"))
    assert (A * 2 - CC * CC - k9n).is_zero()
    say("       hence d_F = d_E exactly (same cosine argument).")

    # ordering
    say("")
    say("A3c exact ordering  d_C < d_F = d_E")
    lhs = k7n - k9n          # = 2a^2+c^2+2c-1 ; >0 <=> cos d_C > cos d_F
    say("       cos d_C - cos d_F = (a^2+2c)-(1-a^2-c^2) = 2a^2+c^2+2c-1")
    say("                         = 10-6sqrt2+2sqrt3-2sqrt6 = %.15f  sign=%+d"
        % (lhs.dec(), lhs.sign()))
    assert lhs.sign() > 0
    say("       cos d_F - cos d_C = %.15f  sign=%+d  (negative: d_F larger)"
        % ((k9n - k7n).dec(), (k9n - k7n).sign()))
    assert (k9n - k7n).sign() < 0
    s1 = Q23(10, 0, 2, 0)
    s2 = Q23(0, 6, 0, 2)
    dd = s1 * s1 - s2 * s2
    say("       certificate: 10+2sqrt3 > 6sqrt2+2sqrt6 (both sides > 0),")
    say("         (10+2sqrt3)^2-(6sqrt2+2sqrt6)^2 = 16-8sqrt3, sign=%+d"
        % dd.sign())
    assert dd.sign() > 0
    say("         <=> 2 > sqrt3 <=> 4 > 3  => squaring valid => cos d_C > cos d_F")
    say("       => d_C < d_F  (arccos strictly decreasing)  [exact]")

    say("")
    say("A3d TERMINAL MEASUREMENTS (Phase A, method 1)")
    degF = math.degrees(math.acos(dia["F"][0].dec() / sqrt(dia["F"][1].dec())))
    degE = math.degrees(math.acos(dia["E"][0].dec() / sqrt(dia["E"][1].dec())))
    degC = math.degrees(math.acos(dia["C"][0].dec() / sqrt(dia["C"][1].dec())))
    say("       d_F = d_E = k9 = arccos[(1-a^2-c^2)/D] = %.12f deg" % degF)
    say("       d_C = k7       = arccos[(a^2+2c)/D]     = %.12f deg" % degC)
    say("       d_max = max_T d_T = k9  (exact strict ordering d_C<d_F=d_E)")
    J_deg = {"dF": degF, "dE": degE, "dC": degC, "dmax": max(degF, degE, degC)}

    # ---------------- witness ----------------------------------------
    def qs(x):
        """Compact exact string over Q + Q*S2 + Q*S3 + Q*S6, e.g. '-1+1*S2'."""
        out, first = [], True
        for coef, name in zip(x.t, (None, "S2", "S3", "S6")):
            if coef == 0:
                continue
            term = ("%s" % (coef,)) if name is None else "%s*%s" % (coef, name)
            if not first and coef > 0:
                term = "+" + term
            out.append(term)
            first = False
        return "".join(out) if out else "0"

    def vs(u):
        return [qs(c) for c in u]

    J["artifact"] = "D26-C20-INDEPENDENT-DMAX-K9-CERTIFICATION-001"
    J["method"] = "METHOD_1_EXACT_ALGEBRAIC_ENUMERATION"
    J["field"] = "Q(sqrt2,sqrt3), Q-basis (1,sqrt2,sqrt3,sqrt6)"
    J["float_used_for_decisions"] = False
    J["carrier"] = {"count": n, "F": fam.count("F"), "E": fam.count("E"),
                    "C": fam.count("C"), "unit_norms_exact": True,
                    "antipodal_closed": True}
    J["tiling"] = {"faces": n, "vertices": len(uniq), "edges": ecount,
                   "euler": len(uniq) - ecount + n, "cells_per_vertex": 3,
                   "face_sides": {"F": 8, "E": 4, "C": 6},
                   "combinatorial_type": "truncated_cuboctahedron_incidence"}
    J["vertex_certificate"] = {
        "statement": "the 48 tiling vertices are the 48 signed permutations "
                     "of (1,a,c) with a=sqrt2-1, c=sqrt3-sqrt2",
        "verified": True}
    J["lemma_B_radius"] = {
        "min_f_exact": {"num": qs(LB_num), "den": qs(LB_den)},
        "min_f_decimal": LB_num.dec() / LB_den.dec(),
        "equals_1_over_D": True,
        "radius_deg": math.degrees(rad),
        "diameter_upper_bound_deg": math.degrees(2 * rad),
        "note": "f=(x.u)^2/|x|^2 minimised exactly over rays and 2D faces"}
    J["diameters"] = {}
    for f in ("F", "E", "C"):
        nn, dd2 = dia[f]
        J["diameters"][f] = {
            "representative": det[f]["rep"], "n_vertices": det[f]["nv"],
            "cos_exact": {"num": qs(nn), "den_sqrt_of": qs(dd2)},
            "cos_decimal": nn.dec() / sqrt(dd2.dec()),
            "angle_rad": math.acos(nn.dec() / sqrt(dd2.dec())),
            "angle_deg": math.degrees(math.acos(nn.dec() / sqrt(dd2.dec()))),
            "attaining_vertex_pairs": [list(p) for p in det[f]["pairs"]],
            "runner_up_cos": det[f]["runner_cos"]}
    J["closed_form"] = {"a": "sqrt2-1", "c": "sqrt3-sqrt2",
                        "D": "9-2sqrt2-2sqrt6",
                        "cos_dF": "(1-a^2-c^2)/D", "cos_dE": "(1-a^2-c^2)/D",
                        "cos_dC": "(a^2+2c)/D", "dF_eq_dE": True,
                        "dC_lt_dF": True}
    J["representatives"] = {}
    for f in ("F", "E", "C"):
        i0 = det[f]["rep_i"]
        flist = []
        for fc in cells[i0]["facets"]:
            flist.append("%s:%s" % (ids[fc["j"]], "|".join(
                str(t) for t in fc["pair"])))
        J["representatives"][f] = {
            "cell": ids[i0],
            "n_constraints": len(cells[i0]["cons"]),
            "n_vertices": len(cells[i0]["rays"]),
            "n_facets": len(cells[i0]["facets"]),
            "facet_bisector:vertex_pair": flist,
            "vertices_canonical": ";".join(
                "(" + ",".join(qs(c) for c in canonical_ray(r)) + ")"
                for r in cells[i0]["rays"])}
    J["assertions"] = "ALL EXACT ASSERTIONS PASS"
    J["terminal_deg"] = J_deg
    J["dmax_statement"] = ("d_max = k9 = arccos[(1-a^2-c^2)/D] "
                           "with a=sqrt2-1, c=sqrt3-sqrt2, "
                           "D=9-2sqrt2-2sqrt6; attained by d_F and d_E; "
                           "d_C=k7 strictly smaller (exact)")
    say("")
    say("STATUS: ALL EXACT ASSERTIONS PASS")
    print("\n".join(L))
    print("@@JSON@@")
    print(json.dumps(J, separators=(",", ":"), sort_keys=True))
    return 0


def _fmt(x):
    """Human-readable exact form (display only)."""
    a, b, c, d = x.t
    out = []
    for coef, name in ((a, ""), (b, "sqrt2"), (c, "sqrt3"), (d, "sqrt6")):
        if coef == 0:
            continue
        if name == "":
            out.append("%s" % (coef,))
        elif coef == 1:
            out.append(name)
        elif coef == -1:
            out.append("-" + name)
        else:
            out.append("%s*%s" % (coef, name))
    return "0" if not out else " + ".join(out).replace("+ -", "- ")


if __name__ == "__main__":
    sys.exit(main())
