# Exact geometry, spectral representation and strict convexity of a spherical Voronoi collision kernel

The version 1.0 supplement accompanies the [article](paper/manuscript.pdf), which studies when a fixed pair of points, rotated together on the unit sphere, lies in the same Voronoi cell. This supplement contains the LaTeX source, the exact finite calculations, the data and code for the vector figures, and the offline [Scientific Geometry Explorer](visualization/explorer.html).

## Explore the geometry

Open [Scientific Geometry Explorer v1.0](visualization/explorer.html) directly in a modern browser. Rotate or zoom the sphere, select a cell type or a particular cell, and adjust a great-circle section in its gnomonic chart. Section lengths are reported in radians and degrees. The Explorer is self-contained and runs offline.

The vector figures are available as SVG and PDF: [spherical partition](paper/figures/partition.svg), [great-circle sections](paper/figures/pencil.svg), and [kernel support and bounds](paper/figures/kernel.svg).

## Reproduce the calculations and figures

The [calculation guide](reproduction/README.md) specifies CPython 3.12.7 and the pinned versions of SymPy and mpmath. Install those dependencies and the [figure-generation dependency](visualization/requirements.txt), then run these commands from the supplement root:

```powershell
python -B visualization/geometry_data.py
python -B visualization/verify_geometry.py
python -B visualization/build_explorer.py
python -B visualization/render_figures.py --font-dir C:\Windows\Fonts
```

Set `--font-dir` to the directory containing the regular and bold Noto Sans font files. Their names and checksums are recorded in [visualization inputs](visualization/INPUTS.md). Font files are installed separately. To build the article, run pdfLaTeX twice from `paper/`, with Latin Modern, AMS fonts, graphicx, booktabs and hyperref available. The verified build used MiKTeX 26.5 and pdfTeX 1.40.29 with shell escape disabled.

See the [mathematical scope](evidence/SCOPE-AND-QUALIFICATIONS.md), [review and reproducibility notes](evidence/REVIEW-AND-REPRODUCIBILITY.md), [AI contribution disclosure](AUTHORSHIP-AND-AI-DISCLOSURE.md) and [rights information](LICENSES.md).
