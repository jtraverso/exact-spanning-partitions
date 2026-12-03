# Reproducibility

The manuscript Markdown is the source for the LaTeX and PDF. The edition uses Pandoc 3.14, XeLaTeX from TeX Live 2026, the author's series preambles under `layout/`, Latin Modern, and DejaVu Sans Mono. The preambles list the required LaTeX packages. The figures are available as vector PDFs, PNGs, and Python sources.

From the repository root, run:

```sh
python -X utf8 preprints/DENSEVT/03_reproducibility/verify_release.py
```

To regenerate both language editions in a separate checkout:

```sh
python -X utf8 preprints/DENSEVT/03_reproducibility/typeset.py \
  preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-en.md \
  preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-es.md \
  preprints/DENSEVT/05_formalization/companion-en.md \
  preprints/DENSEVT/05_formalization/companion-es.md
```

The Python figure sources use Matplotlib 3.10.8. Both accept `--lang es` for the Spanish labels. The TeX builder uses the vector siblings of the figures linked in the Markdown.

The Lean archive uses Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. After checking the archive against the edition manifest, follow its top-level `README.md` for the stable kernel checks. The statement lists and staging script for Comparator are in `f12/comparator.json` and `f12/stage.py`. From inside the extracted project, run `python f12/stage.py staged` to check the two local import closures. The original Comparator and Nanoda transcripts identify the exact pinned source they cover.
