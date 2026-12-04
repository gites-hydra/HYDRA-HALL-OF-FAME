# Reproducing the finite calculations

Use CPython 3.12.7 and the pinned dependencies in [requirements.txt](requirements.txt). The calculations were verified in separate Windows 11 x64 virtual environments. Run these commands from this directory in PowerShell:

```powershell
python -m venv ..\calculation-env
..\calculation-env\Scripts\python.exe -m pip install -r requirements.txt
..\calculation-env\Scripts\python.exe -E -s -B -X utf8 replay.py
```

Run the script with Python assertions enabled. It writes one transient coefficient result to the operating system's temporary directory, prints the combined JSON result to standard output, and checks that the input files remain unchanged.

| Calculation | Reference output | Coverage |
| --- | --- | --- |
| Active-plane and boundary-cycle enumeration | [Boundary trace](expected/boundary.txt) | 26 cells, 48 vertices, 72 Voronoi edges and 144 directed incidences. The field implementation also checks triple incidence, orientation and Euler characteristic. |
| Diameter comparison | [Vertex-pair certificate](expected/diameter.json) | F and E have equal diameters, and C has strictly smaller diameter. Decimal values are for display. |
| Exact moment calculation | [Edge ledger](expected/edge-ledger.json) | 18 oriented edge contributions, the degree-one Gram matrix and the full quadrupole tensors. |
| Moment and interval checks | [Comparison controls](expected/moment-controls.json) | Oriented endpoint matching, perturbed inputs, numerical comparisons and disjoint rounding intervals for earlier expressions. |
| Six degree-one algebraic differences | [Minimal polynomials](expected/coefficient-minpolys.json) | Each difference has minimal polynomial z. |
| Degree-two contraction and strict rational signs | [Contraction and sign record](expected/sign-and-contraction.json) | The difference for the algebraic degree-two expression after multiplication by π² has minimal polynomial z. Strict rational bounds are checked for each sign query, including repeated queries. |

The geometry uses integers and rational arithmetic in the basis (1, √2, √3, √6). The radical brackets are consecutive dyadic points with denominator 2¹⁶⁰. Zero is determined by the field coefficients. Strict inequalities require a rational lower bound above zero or a rational upper bound below zero. The diameter calculation uses a separate rational sign implementation.

The moment checks use SymPy 1.14.0 for symbolic reduction and minimal polynomials. The exact moment formulas follow from Green's identity and the edge orientation convention in the article. The interval checks use Python integers and fractions and the supplied dyadic arithmetic, with outward rounding and bounds for square root, arctangent, π and arccosine. For a displayed decimal m with p decimal places, the nearest-bin consistency check requires strict containment in (m − 1/(2·10ᵖ), m + 1/(2·10ᵖ)). This excludes half ties. The historical rounding rule remains unknown, and the computation compares existing envelopes. Original file names and identifiers are retained for reproducibility.

The [article](../paper/manuscript.pdf) gives the analytic proofs for the shape and regularity of the kernel.
