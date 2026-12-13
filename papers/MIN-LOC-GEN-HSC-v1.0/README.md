# Exact Scale–Time Observability Thresholds in Local Dynamical Systems

**Version 1.0** · HYDRA Research Programme · MIN_LOC_GEN

The article proves the exact scale and time at which a departure-count sensor can distinguish two synchronous local rules on a labelled ring in the specified short-cycle class. Below ring size `N = k + 2`, the two rules give identical readings for every common seed and every positive transition. At and above that size, a reflection-symmetric seed attains the earliest distinction at transition `k + 1`.

- [Article PDF](MANUSCRIPT/main.pdf), [LaTeX source](MANUSCRIPT/main.tex) and [bibliography](MANUSCRIPT/references.bib)
- [Lean source and reproduction guide](REPRODUCTION/README-PUBLIC.md)
- [Scope and qualifications](evidence/SCOPE-AND-QUALIFICATIONS.md) and [review and reproducibility](evidence/REVIEW-AND-REPRODUCIBILITY.md)
- [Authorship and AI disclosure](AUTHORSHIP-AND-AI-DISCLOSURE.md), [rights and licenses](LICENSES.md) and [SHA-256 manifest](MANIFEST.sha256)

To rebuild the article from a disposable copy of `MANUSCRIPT`, run pdfLaTeX, BibTeX on `main`, then pdfLaTeX twice. Keep shell escape disabled. The checked build used MiKTeX 26.5 (pdfTeX 1.40.29), the standard `plain` bibliography style, Latin Modern and AMS fonts. The Lean guide records the separate native Windows replay procedure and its trust assumptions.
