# Inputs and numerical presentation

The exact input hashes are listed in `geometry.json`. The inputs describe the biquadratic geometry and the ordered boundary cycles. The figures and the Explorer display numerical coordinates in binary64 precision. Section calculations treat differences below 2 × 10⁻¹² as boundary coincidences. A separate spherical plane-intersection implementation tested 504 sections using a tolerance of 2 × 10⁻¹⁰ rad. The largest observed absolute difference was below 4.57 × 10⁻¹⁶ rad. Figure 2 evaluates the pencil of sections at 161 offsets. Figure 3 shows the proven bounds, endpoint values and initial tangent.

The figure generator uses these Noto Sans fonts:

| Font | SHA-256 |
| --- | --- |
| `NotoSans-Regular.ttf` | `f5f552c8c5edb61fe6efb824baf4d4de47b1a8689ab4925ff43f7bd6a4ebece5` |
| `NotoSans-Bold.ttf` | `3a08a47daa00cade516425c15c57615aef2fd418ec9811a7b9f465088f92cc05` |

The PDFs use embedded subsets. Standalone font files retain their original terms. [Noto metadata](https://github.com/google/fonts/blob/main/ofl/notosans/METADATA.pb) · [OFL embedding terms](https://software.sil.org/oflt/)
