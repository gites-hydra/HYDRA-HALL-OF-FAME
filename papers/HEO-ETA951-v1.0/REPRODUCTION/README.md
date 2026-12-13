# Checking the recorded ETA951 evidence

Use an unmodified copy of this directory and the Python standard library. The tested interpreter was CPython 3.12.7 x64 on Windows. The commands ran offline from an unrelated working directory against a relocated copy, with isolated mode, site package initialization disabled and bytecode writes disabled.

```text
python -I -S -B REPRODUCTION/check_taylor.py P1
python -I -S -B REPRODUCTION/check_taylor.py P3
python -I -S -B REPRODUCTION/check_central.py
python -I -S -B REPRODUCTION/check_witnesses.py
```

Run the commands from the GitHub candidate root, or replace each script path with its path on your machine. The scripts use the adjacent `certificates` directory and write JSON to standard output. A failed gate exits nonzero. Keep optimization disabled. Verify the SHA-256 manifest against the files before running the checks. The manifest uses the conventional `SHA-256␠␠relative/path` format.

| Command | Expected result and scope |
| --- | --- |
| Taylor P1 | 3,072/3,072 scalar interval assemblies in the recorded lower, upper and bracket shots. |
| Taylor P3 | 7,168/7,168 interval assemblies over 128 steps and 56 components. |
| Central | Exact checks of the stored root signs and 3,072 records, 1,024 tube cells, 128 central steps, 49 signed entries and two sets of seven metric pivots. |
| Witnesses | Exact checks for A, B and B′ in the four selected domains, including the signed first variation, quadratic predictor and three recorded uniform remainder bounds. |

The Taylor checks use exact dyadic interval endpoints, Horner arithmetic and the recorded degree-17 remainder. They check enclosure of the recorded Picard image and the step result, with recorded continuity and clock checks. The central and witness checks use exact rational arithmetic on stored records. The package provides arithmetic checks for selected parts of the proof chain. Coefficients, remainders, Picard images, derivative and transport enclosures originate from the frozen computational instrument. See [the numerical premises and the boundary of the checks](premises.md).

## Historical regeneration and how to obtain the dependencies

A2 used Python 3.12.7 x64 and a preserved copy of python-flint 0.9.0 with FLINT 3.6.0. A fully portable regeneration package remains **BLOCKED**. The generating scripts, their bound corpus and the local backend are outside this candidate. The historical wheel and its hash, complete pip inventory and earlier binary identity were not established.

The matching interpreter release is listed by Python.org. The published python-flint 0.9.0 project gives the supported platforms and package acquisition route. For a separate, authorized environment check one can use a fresh virtual environment, select the platform-compatible binary from the versioned PyPI release using `python -m pip install --only-binary=:all: python-flint==0.9.0`, record its published file hash and verify the imported `flint.__version__` and `flint.__FLINT_VERSION__` against 0.9.0 and 3.6.0. Inspect the built artifact and upstream terms if a source build is needed. The current PyPI artifact is independent of historical binary custody. No new installation was needed for the recorded-evidence checks. [CPython 3.12.7](https://www.python.org/downloads/release/python-3127/) · [python-flint 0.9.0](https://pypi.org/project/python-flint/0.9.0/) · [FLINT v3.6.0](https://github.com/flintlib/flint/releases/tag/v3.6.0)

The A2 record covers selected central and signed stages and the R3B reconstruction on the same backend. Ten R2/R3 domains were inherited as frozen inputs. The later midpoint replay is distinct from the historical midpoint qualification. The P4/P5 finalizer failed historically, R7 was not fully replayed and the single-command wrapper was not verified end to end. A3's 10,240 assemblies differ in scope from the subsequent internal mathematical review of 118 sampled assemblies. Independent enclosure generation and a second validated backend remain open.
