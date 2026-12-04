"""Record bounds used by the frozen geometry replay and check the degree-two contraction."""
from fractions import Fraction
from pathlib import Path
import json

import sympy as sp

import geometry

ROOT = Path(__file__).resolve().parent

def main():
    counts = {"positive": 0, "negative": 0, "zero": 0}
    margins = {"positive": None, "negative": None}
    frozen_sign = geometry.sign

    def trace_sign(coefficients):
        value = frozen_sign(coefficients)
        if value == 0:
            counts["zero"] += 1
            return value
        kind = "positive" if value > 0 else "negative"
        counts[kind] += 1
        bounds = geometry.B
        if value > 0:
            numerator = sum(c * bound[c < 0] for c, bound in zip(coefficients, bounds))
        else:
            numerator = -sum(c * bound[c >= 0] for c, bound in zip(coefficients, bounds))
        margin = Fraction(numerator, geometry.S)
        if margin <= 0:
            raise RuntimeError("The claimed strict sign lacks a rational margin.")
        if margins[kind] is None or margin < margins[kind]:
            margins[kind] = margin
        return value

    geometry.sign = trace_sign
    geometry.load(ROOT / "data/generator-packet.json", ROOT / "expected/boundary.txt")
    ledger = json.loads((ROOT / "expected/edge-ledger.json").read_bytes())
    r2, r3, r6 = (sp.sqrt(k) for k in (2, 3, 6))
    R = 1 + (r2 - 1)**2 + (r3 - r2)**2
    contraction = sum(
        weight * sum(entry**2 for entry in sp.Matrix(face["rhoQ"]).applyfunc(sp.sympify))
        for weight, face in zip((6, 12, 8), ledger["faces"].values())
    )
    actual = sp.expand(sp.radsimp(15 * contraction / (32 * R)))
    target = (507835 - 94830*r2 - 12140*r3 - 120280*r6) / 39192
    z = sp.Symbol("z")
    polynomial = sp.minimal_polynomial(sp.expand(actual - target), z)
    if polynomial != z:
        raise RuntimeError("Degree-two contraction difference is nonzero.")
    print(json.dumps({
        "basis": ["1", "sqrt(2)", "sqrt(3)", "sqrt(6)"],
        "rational_root_bounds_numerators": geometry.B,
        "rational_root_bounds_denominator": geometry.S,
        "strict_sign_checks": counts["positive"] + counts["negative"],
        "counts_including_repeated_queries": counts,
        "smallest_rational_margin_by_sign": {key: str(value) for key, value in margins.items()},
        "degree_two_difference_minpoly": str(polynomial)
    }, indent=2))

if __name__ == "__main__":
    main()

