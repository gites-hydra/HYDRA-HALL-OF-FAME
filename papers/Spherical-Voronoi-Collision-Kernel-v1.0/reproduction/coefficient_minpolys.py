"""Explicit per-coefficient exact check of c1 (supersedes the weak Poly.terms check in v2/v3)."""
import sys, json
sys.dont_write_bytecode = True
import sympy as sp
L = json.load(open(sys.argv[1], encoding="utf-8"))
al = {k: sp.Symbol("alpha_" + k, positive=True) for k in "sml"}
mu = {c: sp.sympify(L["mu_par"][c], locals={("alpha_" + k): al[k] for k in "sml"}) for c in "FEC"}
n = {"F": 6, "E": 12, "C": 8}
S = sp.expand(sum(n[c] * mu[c] ** 2 for c in "FEC"))
s2, s3, s6 = sp.sqrt(2), sp.sqrt(3), sp.sqrt(6)
t = {"s": (1 - 1 / s3) / 2, "m": (1 - 1 / s2) / 2, "l": (1 - s6 / 3) / 2}
target = {("s", "s"): 42 * t["s"], ("m", "m"): 36 * t["m"], ("l", "l"): 30 * t["l"],
          ("s", "m"): 48 * sp.sqrt(t["s"] * t["m"]), ("s", "l"): 36 * sp.sqrt(t["s"] * t["l"]), ("m", "l"): 24 * sp.sqrt(t["m"] * t["l"])}
Z = sp.Symbol("z")
res = {}
for (i, j), tg in target.items():
    if i == j:
        cf = sp.diff(S, al[i], 2) / 2
    else:
        cf = sp.diff(S, al[i], al[j])
    cf = cf.subs({a: 0 for a in al.values()})
    mp = sp.minimal_polynomial(cf - tg, Z)
    res[i + j] = dict(own=str(sp.N(cf, 40)), target=str(sp.N(tg, 40)), minpoly_of_difference=str(mp))
    print(i + j, res[i + j], flush=True)
# also linear/constant terms must vanish (S is homogeneous quadratic in alphas)
res["constant"] = str(S.subs({a: 0 for a in al.values()}))
res["all_exact"] = all(v["minpoly_of_difference"] == "z" for k, v in res.items() if isinstance(v, dict))
print(res["constant"], res["all_exact"])
json.dump(res, open(sys.argv[2], "x", encoding="utf-8"), indent=1)
