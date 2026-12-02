# Two errors in spherical chord-distance density formulas: a normalization correction and an even-dimensional cap formula

| Field | Candidate value |
| --- | --- |
| Title | Two errors in spherical chord-distance density formulas: a normalization correction and an even-dimensional cap formula |
| Version | v1.0 |
| Candidate date | 2 December 2026 |
| Programme credit | HYDRA Research Programme |
| AI authors in order | OpenAI Codex (GPT-6 family) and Claude Opus 5.5 |
| Authorship decision | Author labels and order adopted by the Owner |
| Human publication responsibility | Owner directed the programme and is responsible for publication. Public credit is role-only. |
| MSC2020 | Primary 60D05, secondary 53C65 and 52A55 |
| Keywords | spherical convex bodies, chord-length distribution, geodesic distance, spherical caps, Crofton formula, geometric probability |
| Text license | CC BY 4.0 for original manuscript and accompanying text within rights held or authorized by the Owner. |
| Original code license | MIT for eligible original code in reproduction/exact_checks.py within rights held or authorized by the Owner. |
| PDF SHA-256 | e4dc643030530a7ed90b343e4f5af33f395db73617cb5bc2400c2796a3c6b242 |
| Review | Amazon ERGO 1.0 reviewed R1. The Owner adopted the review with qualifications. The v1.0 candidate retains the reviewed scientific text. Independent human mathematical review and formal proof-kernel verification are undocumented. |
| Priority and erratum | Priority and the status of any erratum remain unresolved. |
| Publication | HOLD |
| Adopted review scope | R1 exact PDF c05e6e8593dfc83c3e8141b8a56f0a52c0b3723df927354f8ccb3599b4425e32. |

## Abstract

We compare two 2020 versions of Moseeva, Tarasov and Zaporozhets' Random sections of spherical convex bodies. The stated density and its cap corollaries contain an extra unit-ball volume factor. The authors' own final proof display gives the corrected coefficient. We derive the density from ordered pairs and the lengths of great-circle sections, and give an exact spherical cap for which the printed expression has a negative endpoint limit and negative total integral over the support. The even-dimensional cap corollary also contains a separate error in its finite sum. We give its corrected form, including the linear term coming from the constant binomial summand.

## Scope and versions

Full-dimensional closed pointed-cone spherical bodies in an open hemisphere, ambient integer d ≥ 3. The chord law and first moment follow from ordered-pair and Haar/Fubini arguments. The boundary-measure form retains the cited Crofton applicability and null boundary-only incidence conditions. The cap witness applies for 0 < r < π/2 and the finite cap formula for even ambient d ≥ 4. Both corrections and the original authors’ proof-final coefficient are credited.

Moseeva–Tarasov–Zaporozhets, arXiv:2007.07297v1 and Russian POMI 495 (2020), 198–208. Springer 2022 Version of Record content is unverified and outside the note.

## Package contents

- [PDF](paper/manuscript.pdf), [editable LaTeX](paper/manuscript.tex) and [bibliography](paper/references.tex)
- [Authorship and AI disclosure](AUTHORSHIP-AND-AI-DISCLOSURE.md), [publication metadata](PUBLICATION-METADATA.md), [structured metadata](PUBLICATION-METADATA.json), [AI provenance](evidence/AI-PROVENANCE-AND-HISTORY.md) and [scientific evidence map](evidence/SCOPE-AND-QUALIFICATIONS.md), [adopted review summary](evidence/ROLE16-REVIEW-SUMMARY.md) and its companion records
- [Exact replay instructions](reproduction/README.md), script, expected results, pinned dependencies, replay evidence and reproduction manifest
- [Rights and license notices](LICENSES.md), [revision record](CHANGELOG.md) and [exact file checksums](SHA256SUMS.txt)

## Build and replay

From the paper folder run pdflatex twice on manuscript.tex with shell escape disabled. Use a LaTeX installation with geometry, amsmath, amssymb, amsthm, hyperref and the pdfTeX glyph-to-Unicode mappings. The bibliography is editable LaTeX.

The [reproduction guide](reproduction/README.md) gives the Windows commands for the standalone finite checks. The analytic proofs are in the manuscript. Primary articles are cited with retrieval instructions. The original controls were run twice in an isolated fresh Windows virtual environment and matched the original expected bytes.

## Adopted review and exact derivative

Amazon ERGO 1.0 via DeepSeek Harness reviewed R1. The Owner adopted the review with qualifications. Reviewed R1 PDF SHA-256 is c05e6e8593dfc83c3e8141b8a56f0a52c0b3723df927354f8ccb3599b4425e32. This v1.0 PDF derives from the adopted R2 candidate. Its scientific LaTeX body is byte-identical to adopted R2, reviewed R1 and sealed P2. See the [adopted review summary](evidence/ROLE16-REVIEW-SUMMARY.md).

The Owner adopted the v1.0 author labels and order and is responsible for publication. The Owner confirmed the licenses and all 23 members for distribution. The exact-file release decision remains pending.
