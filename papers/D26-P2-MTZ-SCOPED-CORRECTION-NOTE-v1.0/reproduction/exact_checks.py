"""Replay the scoped exact regressions from the correction note."""
import json
from fractions import Fraction
from math import factorial

import sympy as sp


def equal(left, right):
    if sp.simplify(left - right) != 0:
        raise ArithmeticError(f"Exact identity failed: {left} != {right}")
    return True


def check_volume_thresholds():
    """Bounds for kappa_j, with rational endpoints for pi."""
    lower_pi, upper_pi = Fraction(157, 50), Fraction(63, 20)
    above = []
    below = []
    for dimension in range(2, 15):
        m, parity = divmod(dimension, 2)
        coefficient = Fraction(1, factorial(m))
        if parity:
            coefficient = Fraction(2 * 4**m * factorial(m), factorial(2*m + 1))
        if dimension <= 12:
            if coefficient * lower_pi**m <= 1:
                raise ArithmeticError("Lower ball-volume bound failed")
            above.append(dimension)
        else:
            if coefficient * upper_pi**m >= 1:
                raise ArithmeticError("Upper ball-volume bound failed")
            below.append(dimension)
    if 2 * upper_pi / 15 >= 1:
        raise ArithmeticError("Tail ratio bound failed")
    return {"lower_bound_gt_one": above, "upper_bound_lt_one": below,
            "subsequent_same_parity_ratios_lt_one": True}


def check_cap_witnesses():
    """Endpoint and mass consequences using the proved first moment/distribution."""
    r, rho = sp.symbols("r rho", positive=True)
    radius = sp.pi / 3
    area = 2*sp.pi * sp.integrate(sp.sin(rho), (rho, 0, radius))
    equal(area, sp.pi)
    boundary = 2*sp.pi * sp.sin(radius)
    hit = sp.sin(radius)
    mean = 2*sp.pi * area / (4*sp.pi)
    conditional_mean = mean / hit
    g = 2*sp.pi * sp.sin(rho) / area
    base_mass = sp.integrate(g, (rho, 0, 2*radius))
    u_end = (4*sp.pi) * mean / (2*sp.pi*area)
    equal(u_end, 1)
    corrected_limit = sp.simplify(g.subs(rho, 2*radius) * (1 - u_end))
    printed_limit = sp.simplify(g.subs(rho, 2*radius) * (1 - sp.pi*u_end))
    printed_mass = 1 + (1 - sp.pi) * (base_mass - 1)
    equal(corrected_limit, 0)
    equal(printed_limit, sp.sqrt(3) * (1 - sp.pi))
    equal(printed_mass, 3 - 2*sp.pi)
    equal(boundary, sp.pi*sp.sqrt(3))
    equal(conditional_mean, sp.pi/sp.sqrt(3))
    area_4 = 4*sp.pi * sp.integrate(sp.sin(rho)**2, (rho, 0, r))
    integral_4 = 2*r - 2*sp.cos(r)**2 * sp.tan(r)
    equal(integral_4, 2*r - sp.sin(2*r))
    equal(integral_4, 2*sp.pi*area_4/(2*sp.pi**2))
    return {"d3_r_pi_over_3": {
        "area": str(area), "boundary": str(boundary), "hit_probability": str(hit),
        "unconditional_mean": str(mean), "conditional_mean": str(conditional_mean),
        "corrected_endpoint": str(corrected_limit),
        "printed_left_endpoint_limit": str(printed_limit),
        "printed_support_integral": str(printed_mass)},
        "d4_kernel_integral_at_2r_matches_first_moment": True}


def check_secant_reduction():
    x = sp.symbols("x", real=True)
    result = {}
    for n in range(9):
        if n == 0:
            integral = x
        else:
            integral = (
                sp.factorial2(2*n - 2) / sp.factorial2(2*n - 1) * sp.tan(x)
                * sum(sp.factorial2(2*l - 1) / sp.factorial2(2*l) * sp.sec(x)**(2*l)
                      for l in range(n))
            )
        result[str(n)] = {"derivative": equal(sp.diff(integral, x), sp.sec(x)**(2*n)),
                          "initial_value": equal(integral.subs(x, 0), 0)}
    return result


def check_even_cap_integrals():
    t, c, z, a0, a1, a2 = sp.symbols("t c z a0 a1 a2", real=True)
    u, u_sec = sp.tan(t/2), sp.sec(t/2)**2
    exact = (
        t - 2*c**2*u,
        t - 4*c**2*u + sp.Rational(2, 3)*c**4*(u_sec + 2)*u,
        t - 6*c**2*u + 2*c**4*(u_sec + 2)*u
        - sp.Rational(2, 15)*c**6*(3*u_sec**2 + 4*u_sec + 8)*u,
    )
    result = {}
    for m, antiderivative in enumerate(exact, 1):
        printed_polynomial = sum((a0, a1, a2)[j] * z**j for j in range(m))
        printed_derivative = z * (printed_polynomial + 2*(z - 1)*sp.diff(printed_polynomial, z))
        derivative = sp.expand(sp.diff(antiderivative, t)).subs(u**2, u_sec - 1)
        result[str(2*m + 2)] = {
            "derivative": equal(sp.expand(derivative), sp.expand((1 - c**2*u_sec)**m)),
            "initial_value": equal(antiderivative.subs(t, 0), 0),
            "printed_derivative_constant": str(printed_derivative.subs(z, 0)),
            "required_derivative_constant": str(((1 - c**2*z)**m).subs(z, 0)),
        }
        equal(printed_derivative.subs(z, 0), 0)
        equal(((1 - c**2*z)**m).subs(z, 0), 1)
    return result


def main():
    report = {
        "status": "PASS",
        "scope": "exact regressions accompanying the analytical proofs",
        "ball_volume_thresholds": check_volume_thresholds(),
        "cap_witnesses": check_cap_witnesses(),
        "secant_reduction_n0_to_8": check_secant_reduction(),
        "even_cap_integrals_d4_d6_d8": check_even_cap_integrals(),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
