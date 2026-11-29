# Exact Certificates for Local Basin Interfaces in 64-Dimensional Threshold Dynamics

**Version 1.0.1 is a proposed editorial revision, not yet released.** The original v1.0 was published on 29 November 2026: https://github.com/gites-hydra/HYDRA-HALL-OF-FAME/releases/tag/BLO-A8-EXACT-BASIN-INTERFACES-v1.0 . This repository is a self-contained fixed-cohort certificate reproduction bundle. It includes the English manuscript, a proof appendix (in the manuscript), a 56-section HTML atlas, original numerical witnesses, selected checkpoint arrays, a frozen starting-point grid, and portable adaptations of the review code. It does not retrain the models, rerun the historical exploratory campaign, or claim to reconstruct the historical selection process from scratch.

## Quick start
Install Python 3.12 and NumPy 2.3.5 in a fresh virtual environment (no other Python package is required by the verifier). In the extracted package directory:
    
    python -m pip install -r requirements.txt
    python -B verify.py --output ../blo-verification-run

Use a new output directory outside this package. Do not use python -O (assertions are verification gates). No internet is required for verification after installing the dependency. The launcher checks every manifested payload file before and after, then compares three result objects with the historical review results. The run performs exact integer/rational replay of the 126 frozen starts and 504 predetermined perturbations and finite binary64 controls, plus exact section and point-membership checks. There are no new initial conditions or new training runs.

To check custody without NumPy:
    
    python -B verify.py --integrity-only --output ../blo-integrity-run

Expected counts: 126 point/box certificates, 504 perturbations, 743 different-label comparisons, 28 faces, 56 sections, 112 half-polygons, 14,336 extrema, 45,500 stored vectors. The program checks the actual records, not just these totals. All recorded grid coordinates and labels are checked, not 45,500 new dynamical replays.

## Package map
- manuscript/manuscript.pdf: compiled manuscript of the proposed revision. manuscript/manuscript.tex and its adjacent TeX files: source, proof appendix, figure and references.
- atlas/index.html: open locally in a browser, 56 visual cards. atlas/index.csv: exact coefficients and labels.
- data/models: selected F, theta, G, C and test_x arrays for the ten frozen seeds; raw array byte hashes in DATA-PROVENANCE.json. Exactly twelve original (seed, test_index) inputs are retained; data/models/TEST-INDEX-MAPPING.json maps each original index to the stored row and its raw digest.
- data/grid: frozen patch selection, generating pair definitions, historical starting vectors and their historical labels. The geometry is regenerated from the stored seeds and definitions.
- data/p0, data/p1, data/face, data/section, data/full: exact numerical certificates, historical finite transcripts, and original summary records.
- code: portable adaptations of the independent reviewer implementation. These are not a second independent review.
- expected: three historical audit result objects, for content comparison.
- REPRODUCIBILITY.md: scope, provenance and execution contract.
- DATA-PROVENANCE.json: original source hashes and export transformations, without private filesystem paths.
- MANIFEST.json: SHA-256 and size of each payload file, excluding the manifest itself.

## Model and scope
The exact real model interprets saved binary64 parameters as dyadic rational numbers, with alpha=7/10, beta=3/10 and h_i(v)=1 iff v_i>0. The floating implementation is separately replayed through t=256; this is not an asymptotic equivalence proof. The selected cohorts are retrospective, not IID. The 45,500 stored vectors reuse certified boxes. Seed labels identify computational instances, not persons. No original FACE/SECTION producer file has authenticated byte identity; the complete records and grid were functionally reconstructed and independently checked. Historical NumPy installation identity is not claimed. Numerical replay and RNG geometry may vary across BLAS/platforms; mismatch is a failure, not an excuse to adjust results. The current portability test uses a relocated directory on Windows with NumPy 2.3.5, not a clean installation or a Linux/macOS certification.

## Release status
Formal authors are GPT-6.2 and Claude Opus 5.5 in that order; the title-page programme attribution is project credit. Exact-file approval and applicable platform declarations remain conditions for release of v1.0.1; v1.0 is already public. Historical HOLD markers in original scientific summary data record past state, not current release authority. See RELEASE-NOTICE.md and AUTHORSHIP-AND-AI-DISCLOSURE.md.

## Direct witness lookup and external custody
For patch 1, direction 1, locate patch_index=1, direction_index=1 in data/section/02-SECTION-WITNESSES.json and data/full/02-PATCH-COVERAGE-WITNESSES.json (records arrays); use patch 1 in FACE records and compare the row in atlas/index.csv. A and B in the figure denote nonpositive and positive sides, not the intercept coefficient. Obtain the manifest SHA-256 from an independently approved release record; compare with the SHA-256 of MANIFEST.json before running the verifier (e.g. Get-FileHash MANIFEST.json -Algorithm SHA256 on Windows). A matching internal manifest alone does not authenticate the archive.

See AUTHORSHIP-AND-AI-DISCLOSURE.md and LICENSE-AND-CITATION.md. Atlas and exact CSV unchanged from v0.2. See CHANGELOG.md.
