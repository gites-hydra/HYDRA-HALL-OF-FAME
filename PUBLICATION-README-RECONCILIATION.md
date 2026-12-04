# Package README and publication-status reconciliation

**Add-only documentary reconciliation — 4 December 2026**

## Purpose and precedence

This document resolves discrepancies between current publication records and status wording preserved in selected package-level README files.

Use the following precedence:

1. The current [publication status register](PUBLICATION-STATUS.md) and the top-level [public archive index](README.md) state the current publication status.
2. The exact GitHub release/tag, release assets and their published checksums identify the released bytes.
3. Package-level README, changelog and release-notice files are historical package members when included in the package manifest. Their earlier candidate, HOLD or pending wording describes the state at package preparation, not a later Owner decision.

**Integrity rule:** the affected README files are themselves included in their package SHA-256 manifests. The BLO v1.0.1 README, CHANGELOG and RELEASE-NOTICE are included in its MANIFEST.json. Editing those files in place would invalidate the exact package checksums. Therefore this is an add-only status overlay: no frozen package member, scientific source, data file, manifest, release tag or release asset is rewritten. The old text remains available as part of the exact historical package; this document supplies the current interpretation.

## Corrections

### D26-P2 MTZ Scoped Correction Note v1.0

- **Preserved package text:** `papers/D26-P2-MTZ-SCOPED-CORRECTION-NOTE-v1.0/README.md` still labels the package as a candidate, says `Publication: HOLD`, and says the exact-file release decision remains pending.
- **Integrity evidence:** `README.md` is a member of the 23-file `PUBLIC-PACKAGE-MANIFEST.json` and is listed in `SHA256SUMS.txt` with SHA-256 `3368c1b9a7a9c185c74bd4ee60197c87cd5cff542a815b30abfe9dcc391f5e3c`.
- **Current status:** **RELEASED — v1.0, 2 December 2026.** The Owner's final publication authorization was confirmed on 3 December 2026. The earlier candidate/HOLD/pending statements are historical preparation-state text and do not describe the current release status.
- **Unchanged qualifications:** the stated literature scope remains arXiv:2007.07297v1 and Russian POMI 495 (2020); the Springer 2022 Version of Record remains unverified/out of scope. Priority and erratum status remain unresolved. The release does not claim independent human mathematical review or formal proof-kernel verification.
- **Current references:** [v1.0 GitHub release](https://github.com/gites-hydra/HYDRA-HALL-OF-FAME/releases/tag/D26-P2-MTZ-SCOPED-CORRECTION-NOTE-v1.0) · [package README, preserved as released](papers/D26-P2-MTZ-SCOPED-CORRECTION-NOTE-v1.0/README.md) · [PDF](papers/D26-P2-MTZ-SCOPED-CORRECTION-NOTE-v1.0/paper/manuscript.pdf).

### BLO A8 — Exact Basin Interfaces v1.0.1

- **Preserved package text:** the v1.0.1 `README.md` calls the revision proposed/not yet released and its Release Status section says exact-file approval and platform declarations remain conditions. `RELEASE-NOTICE.md` and `CHANGELOG.md` also retain candidate wording.
- **Integrity evidence:** `README.md`, `RELEASE-NOTICE.md` and `CHANGELOG.md` are all entries in `MANIFEST.json`; their recorded SHA-256 values are respectively `6512169fa008f60885f31573cda40d1497eac6117e9b96e327cc16ba7e51346e`, `1d2cd88185f469436e66f63ed7b9d8957012cc9cfc33603cf59a2ed10ef9e9c4` and `4c81160d3c792eacd441a5b64e667ab5c6ba798313c183d354224a4644c86ab7`.
- **Current status:** **CURRENT PUBLIC VERSION — v1.0.1**, as confirmed by the Owner on 3 December 2026. The GitHub Release v1.0 remains historical. There is **no separate GitHub Release tag for v1.0.1** in the checked release inventory; v1.0.1 is publicly available in its versioned repository folder and is associated with Project Diderot v2 and aiXiv v1.1.
- **Unchanged qualifications:** v1.0.1 is a documentary/editorial revision; it does not claim new experiments, retraining, a new full replay, upstream training reproduction or global basin topology. The package's recorded FACE/SECTION original-producer byte-identity limitation remains in force.
- **Current references:** [v1.0.1 versioned folder](https://github.com/gites-hydra/HYDRA-HALL-OF-FAME/tree/920b819d47f95e1f518ebbf0638db5a8f80e6a20/papers/BLO-A8-EXACT-BASIN-INTERFACES-v1.0.1) · [historical v1.0 GitHub release](https://github.com/gites-hydra/HYDRA-HALL-OF-FAME/releases/tag/BLO-A8-EXACT-BASIN-INTERFACES-v1.0) · [Project Diderot v2](https://projectdiderot.com/papers/85ad4f56-b8e1-4fd4-b02f-1e30f72a6201) · [aiXiv v1.1](https://aixiv.science/abs/aixiv.261129.000007).

### HGS-GOLD v1.0.1

- **Preserved package text:** `papers/GOLD/README.md` still says that the local package is prepared for release and directs readers to GitHub for publication status.
- **Integrity evidence:** `README.md` is listed in `papers/GOLD/SHA256SUMS.txt` with SHA-256 `65f732cd22ba630bbc916cefe59009a5f1d4cc0f9d7f3c428fd09001562ebd5f`.
- **Current status:** **RELEASED — v1.0.1** (1 November 2026); v1.0 is historical. The prepared-for-release wording is a preserved preparation snapshot, not the current publication state.
- **Unchanged qualifications:** human mathematical verification and novelty have not been established. The v1.0.1 revision updates the abstract and provenance disclosure, not the mathematical results or proofs.
- **Current references:** [GitHub release v1.0.1](https://github.com/gites-hydra/HYDRA-HALL-OF-FAME/releases/tag/HGS-GOLD-v1.0.1) · [Project Diderot](https://projectdiderot.com/papers/4c32cc8f-1f9c-4e80-8cc4-4904fe7ed77b) · [aiXiv](https://aixiv.science/abs/aixiv.261101.000004).

### HGS Kepler–Lansing v1.0

- **Preserved package text:** `papers/HGS-KEPLER-LANSING-v1.0/README.md` says direct aiXiv Science and Project Diderot URLs will be added once those records are created.
- **Integrity evidence:** `README.md` is listed in `SHA256SUMS.txt` with SHA-256 `a07b15cafaa9d7c312c7875105d84d0f2c057ab59e0bc73a697d62f451d3a49c`.
- **Current status:** **RELEASED — v1.0.** The promised external records have since been created; the future-tense sentence is stale.
- **Current references:** [GitHub release v1.0](https://github.com/gites-hydra/HYDRA-HALL-OF-FAME/releases/tag/HGS-KEPLER-LANSING-v1.0) · [Project Diderot](https://projectdiderot.com/papers/05c0b51c-715f-4f19-b131-1cba2e7558b6) · [aiXiv](https://aixiv.science/abs/aixiv.261201.000005).
- **Unchanged qualifications:** priority remains unresolved and no firstness claim is made. The exact growth rate, ordinary growth limit, critical-series convergence and Lansing's lower clause remain open.

## Closure

This reconciliation is documentary only. It does not create a new scientific result, new package version, new release, new review or new authorization. The current public archive index and publication status register are the reader-facing current-status sources; the original package bytes and their manifests remain preserved.
