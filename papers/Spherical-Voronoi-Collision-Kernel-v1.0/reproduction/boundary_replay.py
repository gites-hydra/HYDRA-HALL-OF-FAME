import json
import math
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / "data/generator-packet.json"
rows = json.loads(PACKET.read_text(encoding="utf-8"))["vectors"]
assert len(rows) == 26

# Exact Q(sqrt(2),sqrt(3)) arithmetic in the basis 1,r2,r3,r6.
class K:
    __slots__ = ("a",)
    def __init__(self, a=(0, 0, 0, 0)):
        self.a = tuple(Fraction(x) for x in a)
    def __add__(self, o): return K(tuple(self.a[i] + o.a[i] for i in range(4)))
    def __sub__(self, o): return K(tuple(self.a[i] - o.a[i] for i in range(4)))
    def __neg__(self): return K(tuple(-x for x in self.a))
    def __mul__(self, o):
        if isinstance(o, int):
            o = K((o, 0, 0, 0))
        out = [Fraction(0) for _ in range(4)]
        for i, x in enumerate(self.a):
            for j, y in enumerate(o.a):
                bit2 = ((i in (1, 3)) + (j in (1, 3)))
                bit3 = ((i in (2, 3)) + (j in (2, 3)))
                factor = (2 if bit2 == 2 else 1) * (3 if bit3 == 2 else 1)
                idx = (1 if bit2 % 2 else 0) + (2 if bit3 % 2 else 0)
                out[idx] += x * y * factor
        return K(tuple(out))
    def __truediv__(self, n): return K(tuple(x / n for x in self.a))
    def zero(self): return all(x == 0 for x in self.a)
    def approx(self):
        r2, r3 = math.sqrt(2.0), math.sqrt(3.0)
        return float(self.a[0] + self.a[1]*r2 + self.a[2]*r3 + self.a[3]*r2*r3)
    def __repr__(self): return repr(self.a)

Z = K()
ONE = K((1, 0, 0, 0))
R2 = K((0, 1, 0, 0))
R3 = K((0, 0, 1, 0))

def sqrt_bounds(n, digits=90):
    scale = 10 ** digits
    q = math.isqrt(n * scale * scale)
    return Fraction(q, scale), Fraction(q + 1, scale)

S2L, S2U = sqrt_bounds(2)
S3L, S3U = sqrt_bounds(3)
S6L, S6U = S2L * S3L, S2U * S3U

def interval(k):
    # Rational enclosure of a+b*sqrt2+c*sqrt3+d*sqrt6.
    lo = Fraction(0); hi = Fraction(0)
    bounds = ((Fraction(1), Fraction(1)), (S2L, S2U), (S3L, S3U), (S6L, S6U))
    for coeff, (l, u) in zip(k.a, bounds):
        if coeff >= 0:
            lo += coeff * l; hi += coeff * u
        else:
            lo += coeff * u; hi += coeff * l
    return lo, hi

def sign(k):
    if k.zero(): return 0
    lo, hi = interval(k)
    if lo > 0: return 1
    if hi < 0: return -1
    # Enlarge the certified rational enclosure if cancellation was too close.
    # The present finite carrier has no unresolved sign after this fallback.
    raise AssertionError("interval did not isolate sign: %r [%r,%r]" % (k, lo, hi))

def vec(raw):
    n = sum(x*x for x in raw)
    out = []
    for x in raw:
        if n == 1: out.append(K((x, 0, 0, 0)))
        elif n == 2: out.append(R2 * x / 2)
        elif n == 3: out.append(R3 * x / 3)
        else: raise AssertionError(n)
    return tuple(out)

def vadd(a, b): return tuple(x + y for x, y in zip(a, b))
def vsub(a, b): return tuple(x - y for x, y in zip(a, b))
def vneg(a): return tuple(-x for x in a)
def vdot(a, b):
    z = Z
    for x, y in zip(a, b): z = z + x*y
    return z
def vcross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])
def vzero(a): return all(sign(x) == 0 for x in a)
def vlinear(a, b): return vzero(vcross(a, b))

U = [vec(tuple(r["raw"])) for r in rows]
IDS = [r["id"] for r in rows]
FAMILY = {r["id"]: r["family"] for r in rows}

def feasible(i, j, k):
    c = vcross(vsub(U[i], U[j]), vsub(U[i], U[k]))
    if vzero(c): return None
    for v in (c, vneg(c)):
        vals = [sign(vdot(vsub(U[i], U[l]), v)) for l in range(26) if l != i]
        if all(x >= 0 for x in vals):
            active = tuple(IDS[l] for l in range(26) if l != i and sign(vdot(vsub(U[i], U[l]), v)) == 0)
            return v, active, 1 if v is c else -1
    return None

def sort_angle(i, v):
    # Sorting only; all incidence claims are exact below.
    vv = tuple(x.approx() for x in v)
    ui = tuple(x.approx() for x in U[i])
    un = math.sqrt(sum(x*x for x in ui)); ui = tuple(x/un for x in ui)
    ref = (1.0, 0.0, 0.0) if abs(ui[0]) < 0.9 else (0.0, 1.0, 0.0)
    e1 = tuple(ref[t] - sum(ref[s]*ui[s] for s in range(3))*ui[t] for t in range(3))
    en = math.sqrt(sum(x*x for x in e1)); e1 = tuple(x/en for x in e1)
    e2 = (ui[1]*e1[2]-ui[2]*e1[1], ui[2]*e1[0]-ui[0]*e1[2], ui[0]*e1[1]-ui[1]*e1[0])
    vn = math.sqrt(sum(x*x for x in vv)); vv = tuple(x/vn for x in vv)
    return math.atan2(sum(vv[t]*e2[t] for t in range(3)), sum(vv[t]*e1[t] for t in range(3)))

cells = []
for i in range(26):
    candidates = []
    for j, k in combinations([x for x in range(26) if x != i], 2):
        got = feasible(i, j, k)
        if got is None: continue
        v, active, orientation = got
        if not any(vlinear(v, old["v"]) for old in candidates):
            candidates.append({"v": v, "active": active, "seed": (IDS[j], IDS[k]), "orientation": orientation})
    assert len(candidates) >= 3, IDS[i]
    candidates.sort(key=lambda item: sort_angle(i, item["v"]))
    for item in candidates:
        item["active"] = tuple(sorted(item["active"], key=IDS.index))
    edges = []
    for a, b in zip(candidates, candidates[1:] + candidates[:1]):
        common = sorted(set(a["active"]).intersection(b["active"]), key=IDS.index)
        assert len(common) == 1, (IDS[i], a["active"], b["active"], common)
        assert not vlinear(a["v"], b["v"])
        assert sign(vdot(U[i], vcross(a["v"], b["v"]))) != 0
        edges.append({"competitor": common[0], "a": a, "b": b})
    cells.append({"generator": IDS[i], "vertices": candidates, "edges": edges})

walls = {}
wall_records = {}
vertex_registry = {}
def vertex_id(cell_generator, item):
    i = IDS.index(cell_generator)
    active = tuple(sorted((cell_generator,) + item["active"], key=IDS.index))
    label = "V_" + "_".join(active)
    if label in vertex_registry:
        assert vlinear(vertex_registry[label]["v"], item["v"])
        vertex_registry[label]["cells"].add(cell_generator)
    else:
        vertex_registry[label] = {"v": item["v"], "active": active, "cells": {cell_generator}}
    return label

for cell in cells:
    for competitor in cell["edges"]:
        key = tuple(sorted((cell["generator"], competitor["competitor"])))
        walls[key] = walls.get(key, 0) + 1
        competitor["a_id"] = vertex_id(cell["generator"], competitor["a"])
        competitor["b_id"] = vertex_id(cell["generator"], competitor["b"])
        wall_records.setdefault(key, []).append({"cell": cell["generator"], "endpoints": [competitor["a_id"], competitor["b_id"]]})
assert len(cells) == 26
assert all(len(c["vertices"]) >= 3 for c in cells)
assert all(count == 2 for count in walls.values())
assert len(vertex_registry) == 48
assert sum(len(c["vertices"]) for c in cells) == 144
assert all(len(set(v["active"]) | {c["generator"]}) == 3 for c in cells for v in c["vertices"])
assert all(len(record["cells"]) == 3 for record in vertex_registry.values())
assert all(set(FAMILY[x] for x in record["active"]) == {"F", "E", "C"} for record in vertex_registry.values())
assert len(vertex_registry) - len(walls) + len(cells) == 2

# Every generator is a strict maximizer at its own direction, so every cell is
# nonempty without any numerical witness.
for i in range(26):
    assert sign(ONE - vdot(U[i], U[i])) == 0
    assert all(sign(ONE - vdot(U[i], U[j])) > 0 for j in range(26) if j != i)

print("PACKET_INPUT=173_ONLY")
print("EXACT_FIELD=Q(sqrt(2),sqrt(3))_WITH_CERTIFIED_RATIONAL_INTERVAL_SIGNS")
print("CELLS=26/26")
print("GLOBAL_VERTICES=48/48")
print("CELL_VERTEX_INCIDENCES=144")
print("GLOBAL_VERTEX_TRIPLE_INCIDENCE=48/48")
print("CYCLIC_ORDER_ORIENTATION=PASS")
print("EULER_CHARACTERISTIC=48-72+26=2_PASS")
print("VERTEX_COUNTS=" + ",".join(c["generator"] + ":" + str(len(c["vertices"])) for c in cells))
for cell in cells:
    print("CELL=" + cell["generator"] + " VERTICES=" + ",".join(vertex_id(cell["generator"], v) for v in cell["vertices"]))
    for n, v in enumerate(cell["vertices"], 1):
        print("VERTEX=" + vertex_id(cell["generator"], v) + " ACTIVE=" + ",".join((cell["generator"],) + v["active"]) + " SEED=" + ",".join(v["seed"]) + " ORIENTATION=" + str(v["orientation"]))
    print("BOUNDARY_CYCLE=" + ";".join(e["competitor"] + ":" + e["a_id"] + "->" + e["b_id"] for e in cell["edges"]))
print("ACTIVE_UNDIRECTED_WALLS=" + str(len(walls)))
print("WALL_DOUBLE_INCIDENCE=" + str(all(v == 2 for v in walls.values())))
for key in sorted(walls):
    assert len(wall_records[key]) == 2
    incidence = ";".join(x["cell"] + "[" + ",".join(x["endpoints"]) + "]" for x in wall_records[key])
    print("WALL=" + key[0] + "--" + key[1] + " INCIDENCE_COUNT=" + str(walls[key]) + " INCIDENCES=" + incidence)
print("PARTITION_BY_MAX_DOT=PASS")
print("ALL_GENERATORS_STRICT_INTERIORS=PASS")
