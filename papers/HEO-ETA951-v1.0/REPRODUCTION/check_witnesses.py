"""Exact interval arithmetic for the R3B section certificate."""
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt
import json

from pathlib import Path
import sys

if not __debug__ or sys.flags.optimize:
    raise RuntimeError("assertions disabled")

DATA = Path(__file__).resolve().parent / "certificates"
I = range(7)
SCALE = 2**64
ETA = F(951, 1000)


def read(path):
    return json.loads(path.read_bytes())


def rng(pair):
    low, high = map(F, pair)
    assert low <= high
    return low, high


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def scale(a, v):
    return tuple(sorted((a[0]*v, a[1]*v)))


def sub(a, b):
    return add(a, scale(b, -1))


def lin(A, v):
    return [tuple(map(sum, zip(*(scale(a, x) for a, x in zip(row, v, strict=True)))))
            for row in A]


def vec_add(a, b):
    return [add(x, y) for x, y in zip(a, b, strict=True)]


def vec_sub(a, b):
    return [sub(x, y) for x, y in zip(a, b, strict=True)]


def norm_sq(box, G):
    assert len(box) == 7
    return max(sum(v[i]*G[i][j]*v[j] for i, j in product(I, repeat=2))
               for v in product(*box))


def point(v):
    return [(x, x) for x in v]


def upper_sqrt(x, scale=SCALE):
    q = F(isqrt((x*scale**2).__floor__()), scale)
    return q if q*q == x else q+F(1, scale)


def ldl_diag(G, shift=0):
    L = [[F(int(i == j)) for j in I] for i in I]
    D = []
    for j in I:
        D.append(G[j][j]-shift-sum(L[j][k]**2*D[k] for k in range(j)))
        assert D[j] > 0
        for i in range(j+1, 7):
            L[i][j] = (G[i][j]-sum(L[i][k]*D[k]*L[j][k] for k in range(j)))/D[j]
    return D


def as_json(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {k: as_json(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [as_json(v) for v in value]
    return value


def vec(data, key):
    ans = list(map(rng, data[key]))
    assert len(ans) == 7
    return ans


def intersection(a, b):
    return rng([max(a[0], b[0]), min(a[1], b[1])])


def magnitude(pair):
    return max(map(abs, rng(pair)))


def load_options():
    old = read(DATA / 'r3-certificate.json')
    k = {key:F(value) for key,value in read(DATA / 'constants.json')['constants'].items()}
    assert F(old['gamma']) == k['central'] < ETA
    metric = read(DATA / 'P4-METRIC.json')
    G = [list(map(F, row)) for row in metric['G']]
    assert G == list(map(list, zip(*G)))
    D = ldl_diag(G)
    ldl_diag(G, shift=1)
    central = read(DATA / 'P3.json')
    assert central['K'] == [1,1,-1,1,-1,-1,-1]
    sigma = max(sum(F(x) for x in row) for row in metric['radii'])
    gamma_mid = F(read(DATA / 'constants.json')['central_midpoint_norm_bracket'][1])
    assert k['central'] == gamma_mid + k['conv']*sigma
    mid = [list(map(F, row)) for row in metric['center']]
    ldl_diag([[gamma_mid**2*G[i][j] -
               sum(mid[a][i]*G[a][b]*mid[b][j] for a,b in product(I,repeat=2))
               for j in I] for i in I])
    assert norm_sq([(-1,1)]*7,G) <= k['conv']**2
    for i,j in product(I,repeat=2):
        a,b = rng(central['DS0_exact'][i][j])
        err = F(metric['radii'][i][j])
        assert mid[i][j]-err <= a <= b <= mid[i][j]+err
    b_r2 = read(DATA / 'enclosures-v9.json')['signed_p']
    domains = {}
    files = {tag: DATA / f"domain-{tag}.json" for tag in ("v5", "t4", "t7", "t8")}
    for name, path in files.items():
        d = read(path)
        refined = d['schema'] == 'HEO_ETA951_R3B_TIGHT_DOMAIN_V1'
        assert refined or d['schema'] == 'HEO_ETA951_R2_SIGNED_INTEGRALS_V3'
        assert d['q_src'] == central['q_src']
        if not refined:
            assert d['signed_p'] == b_r2
        assert list(map(F, d['ldl_D'])) == D
        w2 = sum(D[o]/(D[i]*D[j])*magnitude(d['endpoint_W_transformed_box'][o][i][j])**2
                 for o,i,j in product(I,repeat=3))
        m2 = sum(D[i]/D[j]*magnitude(d['endpoint_mixed_transformed_box'][i][j])**2
                 for i,j in product(I,repeat=2))
        assert w2 == F(d['endpoint_W_G_upper_squared']) and m2 == F(d['endpoint_mixed_G_upper_squared'])
        R, cap, clock, tube = map(F, (d['R'], d['H0'],d['min_clock_lower'],d['r']))
        assert R > 0 and cap > 0 and clock > F(1, 10)
        assert 0 < tube < F(1,100) and F(d['w']) == k['H']*tube+k['D']*cap < 1
        assert all(F(d[key]) < 1 for key in ('w_back','center_w','center_w_back'))
        # The recorded finite Picard/majorant updates each preserve containment.
        initial = (F(d['J_dual']) if refined else k['M'])*R+F(d['P'])*cap
        if refined:
            assert initial == F(d['initial'])
            assert initial+k['H']*tube**2/2+k['D']*cap*tube < tube
            ct = F(d['center_r'])
            ci = F(d['P'])*cap
            assert ci == F(d['center_initial']) and 0 < ct < F(1,100)
            assert ci+k['H']*ct**2/2+k['D']*cap*ct < ct
            cw = k['H']*ct+k['D']*cap
            assert cw == F(d['center_w']) < 1
            assert F(d['center_p_error'])*(1-cw) >= cw*F(d['P'])+k['D']*ct
            for key, quantity in [('backward_weights','w_back'),('center_backward_weights','center_w_back')]:
                values = list(map(F,d[key]))
                assert len(values)==128 and max(values)==F(d[quantity]) < 1
            assert all(len(d[key])==7 for key in ('norm_columns','norm_rows'))
        assert 2*initial < F(1,100) and 2*k['H']*initial+2*k['D']*cap < 1
        step = 2*initial
        for _ in range(6):
            step = initial+k['H']*step**2/2+k['D']*cap*step
        assert step <= tube
        W, L = upper_sqrt(w2,1), upper_sqrt(m2,100)
        if name in old['domains']:
            ref = old['domains'][name]
            assert (R,cap,W,L) == tuple(F(ref[q]) for q in ('R_dom','Hcap','W','K_m'))
            kap = F(ref['kappa'])
        else:
            kap = F(17,4)
        while F(d['P'])+cap*(k['H']*kap**2/2+k['D']*kap) >= kap:
            kap += F(1,100)
            assert kap*cap < F(1,100)
        assert kap*cap < F(1,100)
        B = F(ceil(k['conv']*(k['He']*kap**2/2+k['De']*kap)))
        if name in old['domains']:
            assert B == F(ref['B']) and kap == F(ref['kappa'])
        cdom = k['central'] + W*R + L*cap
        # A domain with cdom >= 1 can still contain a smaller certified ball.
        domains[name] = dict(R=R, cap=cap, W=W, L=L, kappa=kap, B=B, clock=clock,
                             tube=tube, c_domain=cdom)
    return k, G, central, old, domains


def variation_info(file, k, G, central, old):
    d = read(file)
    assert d['schema'] == 'HEO_ETA951_R3B_SIGNED_VARIATIONS_V1'
    assert d['A'] == central['DS0_exact'] and d['q_src'] == central['q_src']
    assert d['cells'] == 1024 and d['segments'] == 128
    assert F(d['inverse_max_residual']) < 1 and F(d['min_central_clock']) > F(1,10)
    r2 = read(DATA / 'enclosures-v9.json')['signed_p']
    r3 = read(DATA / 'enclosures-r3-x4.json')['signed_p']
    assert d['b_r2'] == r2 and d['b_r3'] == r3
    b = vec(d,'b')
    assert b == [intersection(x,y) for x,y in zip(vec(d,'b_raw'),map(rng,r3),strict=True)]
    assert all(hi-lo < y-x for (lo,hi),(x,y) in zip(b,map(rng,r3),strict=True))
    A = [[rng(a) for a in row] for row in d['A']]
    fixed_op = [[sub((int(i==j),)*2,A[i][j]) for j in I] for i in I]
    v, u = (list(map(F,d[key])) for key in ('v','u'))
    E1 = vec_sub(b, lin(fixed_op,v))
    fixed, mixed, spatial, combined, direct = (vec(d,key) for key in
        ('S_hh','twice_S_zh_v','S_zz_vv','D2_combined','D2_direct'))
    separate = vec_add(vec_add(fixed, mixed),spatial)
    for x,y,z in zip(separate,direct,combined,strict=True):
        assert intersection(intersection(x,y),z)
    E2 = vec_sub(combined, lin(fixed_op,u))
    # Controls quantify actual incompatible interval projections.
    omit_K = [scale(interval, sign) for interval,sign in zip(vec(d,'b_raw'),central['K'],strict=True)]
    omitted_mixed = vec_sub(vec_add(fixed,spatial),lin(fixed_op,u))
    doubled_u = vec_sub(combined,lin(fixed_op,[2*x for x in u]))
    assert omit_K[2][1] < b[2][0]
    assert E2[4][1] < omitted_mixed[4][0]
    assert E2[1][1] < doubled_u[1][0]
    result = dict(v=v,u=u,nv=upper_sqrt(norm_sq(point(v),G)), nu=upper_sqrt(norm_sq(point(u),G)),
                  E1=upper_sqrt(norm_sq(E1,G)), E2=upper_sqrt(norm_sq(E2,G)),
                  E1_box=E1,E2_box=E2, v_star_error=upper_sqrt(norm_sq(E1,G))/(1-k['central']),
                  controls=dict(no_K_b_component_2=[omit_K[2],b[2]],
                                omitted_mixed_residual_component_4=[omitted_mixed[4],E2[4]],
                                double_u_residual_component_1=[doubled_u[1],E2[1]]))
    assert result['E1'] < F(old['predictor']['E_upper'])
    return result, {}


def uniform_info(records, k, G, u, second):
    uniform = {}
    for row in records:
        H,P,initial,tube,clock,w,error,wb,Ju,init_error = (
            F(row[key]) for key in ('H','P_combined','initial','perturbation_tube','min_clock','w',
                                   'direction_error','w_back','Jcu','initial_second_error'))
        weights = list(map(F,row['weights']))
        assert H not in uniform and H > 0 and len(weights)==128 and max(weights)==wb < 1
        u_inf = max(map(abs,u))
        assert initial == H*P+H**2/2*k['M']*u_inf
        assert 0 < tube < F(1,100) and initial+k['H']*tube**2/2+k['D']*H*tube < tube
        assert w == k['H']*tube+k['D']*H < 1 and clock > F(1,10)
        assert error*(1-w) >= k['M']*H*u_inf+w*P+k['D']*tube
        assert init_error*(1-w) >= (k['He']*tube+k['De']*H)*Ju
        values = vec(row,'Q_second')
        assert all(x[0] <= y[1] and y[0] <= x[1] for x,y in zip(values,second,strict=True))
        m2 = F(row['Q_second_G_upper'])
        assert m2**2 >= norm_sq(values,G)
        uniform[H] = m2
    return uniform


def check_witness(name, witness, claim, domains, gamma, predictor, uniform):
    existence = witness["existence"]
    e = domains[existence["domain"]]
    a = domains[witness["attraction_domain"]]
    H, target, rho, limit, attraction = (
        F(witness[key]) for key in ("H", "target", "rho", "rho_sup", "attraction_c")
    )
    r, inner, dm, residual, c, delta, dist = (
        F(existence[key])
        for key in ("r", "r_inner", "dm", "residual", "c", "fix_error", "dist")
    )
    cover, m2 = F(existence["cover"]), F(existence["M2"])
    assert target == ETA == F(existence["target"]) and F(existence["H"]) == H
    assert existence["mode"] == "quadratic" and 0 <= H <= cover and uniform[cover] == m2 >= 0
    assert dm == H * predictor["nv"] + H**2 * predictor["nu"] / 2
    assert residual == predictor["E1"] * H + m2 * H**2 / 2
    assert H <= e["cap"] and e["clock"] > 0 and dm + r <= e["R"]
    assert c == gamma + e["L"] * H + e["W"] * (dm + r) and 0 < c < target
    assert F(existence["c_squared"]) == c**2
    assert residual + c * r < r
    assert F(existence["slack"]) == r - residual - c * r
    if H:
        assert 0 < inner <= r
        c_inner = gamma + e["L"] * H + e["W"] * (dm + inner)
        assert c_inner <= c and residual + c_inner * inner < inner
        assert delta == min(inner, residual / (1 - c_inner))
    else:
        assert inner == residual == dm == delta == 0
    assert dist == dm + delta
    assert H <= a["cap"] and a["clock"] > 0 and dist + rho <= a["R"]
    assert 0 < rho < limit
    assert attraction == gamma + a["L"] * H + a["W"] * (dist + rho) and 0 < attraction < target
    assert F(witness["attraction_c_squared"]) == attraction**2
    assert (H, rho, attraction, attraction**2) == tuple(
        F(claim[key]) for key in ("H", "rho", "c_attr", "c_attr_squared")
    )
    assert (existence["domain"], witness["attraction_domain"]) == (
        claim["existence_domain"], claim["attraction_domain"]
    )
    margins = e["cap"] - H, a["cap"] - H, a["R"] - (dist + rho), target - attraction
    assert margins == tuple(
        F(claim["margins"][key]) for key in ("H_cap_existence", "H_cap_attraction", "R_attraction", "c_attr")
    )
    summaries = {
        "0": (F(0), F("0.0001960784"), F("0.95092"), None),
        "10": (F(1, 20000), F("0.0000205155"), F("0.944516"), F("0.89211")),
        "11": (F(107, 2000000), F("0.000000351529"), ETA, F("0.904401")),
    }
    expected_H, radius_floor, c_ceiling, full_ceiling = summaries[name]
    assert H == expected_H and rho >= radius_floor and attraction < c_ceiling
    if full_ceiling is not None:
        assert attraction**2 < full_ceiling
    return {"tradeoff_index": int(name), "H": H, "rho": rho, "c_attr": attraction,
            "full_return_bound": attraction**2, "existence_domain": claim["existence_domain"],
            "attraction_domain": claim["attraction_domain"]}


def main():
    constants, metric, central, r3, domains = load_options()
    certificate = read(DATA / "r3b-certificate.json")
    claims = read(DATA / "claims.json")["claims"]
    assert read(DATA / "enclosures-r3-x4.json")["q_src"] == central["q_src"]
    assert read(DATA / "enclosures-v9.json")["q_src"] == central["q_src"]
    assert read(DATA / "enclosures-v9.json")["signed_p"] == read(DATA / "enclosures-r3-x4.json")["signed_p"]
    predictor, uniform = variation_info(DATA / "variations-v1.json", constants, metric, central, r3)
    for name in ("variations-extension.json", "variations-extension-2.json", "variations-extension-3.json"):
        extension = read(DATA / name)
        assert extension["q_src"] == central["q_src"]
        assert extension["v"] == as_json(predictor["v"]) and extension["u"] == as_json(predictor["u"])
        more = uniform_info(extension["quadratic"], constants, metric, predictor["u"], predictor["E2_box"])
        assert not uniform.keys() & more.keys()
        uniform.update(more)
    for key in ("nv", "nu", "E1", "E2"):
        assert predictor[key] == F(certificate["predictor"][key])
    for key in ("v", "u", "E1_box", "E2_box"):
        assert as_json(predictor[key]) == certificate["predictor"][key]
    assert F(certificate["gamma"]) == constants["central"]
    for name, actual in domains.items():
        recorded = certificate["domains"][name]
        for key in ("R", "cap", "W", "L", "kappa", "B", "clock", "tube", "c_domain"):
            assert actual[key] == F(recorded[key]), (name, key)
    assert set(domains) == set(certificate["domains"])
    assert [row["tradeoff_index"] for row in claims] == [0, 10, 11]
    results = [
        check_witness(str(row["tradeoff_index"]), certificate["tradeoff"][str(row["tradeoff_index"])],
                      row, domains, constants["central"], predictor, uniform)
        for row in claims
    ]
    assert domains["t8"]["R"] - results[0]["rho"] == F(1, 10**12)
    print(json.dumps(as_json({"status": "PASS", "witnesses": results, "domains_checked": list(domains),
                              "uniform_rows_checked": len(uniform), "signed_components": 7,
                              "scope": "exact arithmetic on stored conditional enclosures"})))


if __name__ == "__main__":
    main()
