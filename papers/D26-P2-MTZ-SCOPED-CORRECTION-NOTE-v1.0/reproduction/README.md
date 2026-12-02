# Exact checks for the correction note

The analytic arguments are in the manuscript. This script checks finite algebraic identities with exact arithmetic, including rational comparisons using $157/50<\pi<63/20$. It ports the relevant sealed dimension and secant controls as a focused review supplement. The manuscript's proof of unit mass supplies the identity used in the printed support-mass calculation.

- $d=3$, $r=\pi/3$. Check area, boundary area, both chord means, true and printed endpoint values, and the total printed integral on the support.
- Ambient $d\ge3$. Check the finite volume bounds and the upper bound on the same-parity tail ratio.
- The even-dimensional cap. Check the secant primitive for $n=0,\ldots,8$, the corrected derivatives and zero initial values in $d=4,6,8$, the $d=4$ endpoint, and the printed derivative's constant-coefficient obstruction in the same three dimensions.

These are finite regression checks. The Stiefel law, Crofton applicability, density normalization for general $K$, and recurrence for all relevant $n$ are established or qualified in the manuscript's mathematical arguments.

## Replay

From this directory with Windows CPython 3.12 and the packages in requirements.txt, run the following commands.

```powershell
python -m venv .venv
.\.venv\Scripts\python.exe -m pip install -r requirements.txt
.\.venv\Scripts\python.exe -I exact_checks.py
```

The check itself runs offline. Installing dependencies requires a package source or local wheels. Expect a JSON report with status PASS and the values in expected-results.json. An identity failure exits nonzero. The sign decisions use no floating-point evaluation. The standalone script and expected results are sufficient to replay. Original third-party articles are available from the manuscript bibliography and the source locator table below.

| Article | Retrieval | Main locators |
| --- | --- | --- |
| Moseeva–Tarasov–Zaporozhets, English preprint | [arXiv record](https://arxiv.org/abs/2007.07297), version v1 | pp. 3–4 statements and cap proofs, p. 7 eq. (4), p. 8 eq. (8), p. 9 final proof |
| Moseeva–Tarasov–Zaporozhets, Russian original | [Math-Net.Ru record](https://www.mathnet.ru/eng/znsl7056), full-text PDF link | pp. 200–201 statements and cap proofs, p. 205 eq. (4), p. 206 eq. (8), pp. 207–208 final proof |
| Schneider–Weil | [Book DOI](https://doi.org/10.1007/978-3-540-78859-1) | §6.5, Theorem 6.5.2(b), pp. 259–262 |
| Kreuml–Mordhorst | [Journal DOI](https://doi.org/10.3934/dcds.2021083), [author preprint](https://arxiv.org/abs/2011.11562) | Theorems 4.3–4.4 |

The archive is a publication candidate. The replay emits synthetic exact regression values. See the [rights notice](../LICENSES.md) for the status of the code and generated outputs.
