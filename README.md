# Exact spanning path and cycle partitions in dense vertex-transitive graphs

Juan Pablo Traverso Gianini · Preprint 1.0 · December 3, 2026 · [Read on alphaXiv](https://www.alphaxiv.org/abs/2612.spanning-path-cycle-partitions) · DOI [10.5281/zenodo.24787861](https://doi.org/10.5281/zenodo.24787861)

In a dense connected vertex-transitive graph, the surviving vertices after bounded vertex and edge deletions can be partitioned into paths and cycles of prescribed orders. Both ends of every path may be specified. In a bipartite graph, parity and the balance between the two parts are the only further conditions. The same preselected partition of the host supports marked cycles with exact gaps and spanning subdivisions with prescribed roots and lengths.

## Manuscript and formalization

| Material | Files |
|---|---|
| English manuscript | [PDF](preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-en.pdf) · [Markdown](preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-en.md) · [LaTeX](preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-en.tex) |
| Spanish manuscript | [PDF](preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-es.pdf) · [Markdown](preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-es.md) · [LaTeX](preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-es.tex) |
| English Lean companion | [PDF](preprints/DENSEVT/05_formalization/companion-en.pdf) · [Markdown](preprints/DENSEVT/05_formalization/companion-en.md) · [LaTeX](preprints/DENSEVT/05_formalization/companion-en.tex) |
| Spanish Lean companion | [PDF](preprints/DENSEVT/05_formalization/companion-es.pdf) · [Markdown](preprints/DENSEVT/05_formalization/companion-es.md) · [LaTeX](preprints/DENSEVT/05_formalization/companion-es.tex) |
| Proof archive | [Pinned Lean project](preprints/DENSEVT/05_formalization/SL-A13-X06-Lean-v1.3.zip) · [SHA-256 manifest](preprints/DENSEVT/04_integrity/SHA256SUMS) |
| Palomar registration | [PALOMAR-2026-12-03-000114](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000114&version=1) (version 1) · [Registered Lean source](https://github.com/jtraverso/exact-spanning-partitions/tree/8fc12cf68eef164fbc8e6c527d8c42c9d50b51e5) |
| Validation | [Edition audit](publication/AUDIT.md) · [Mathematical audit](preprints/DENSEVT/02_validation/technical-proof-audit.md) · [Source and reference audit](preprints/DENSEVT/02_validation/references-and-priority.md) |
| Reproduction | [Commands and tools](preprints/DENSEVT/03_reproducibility/README.md) |

The minimum allowed component order in the upper bound is $O(\alpha^{-6})$, where the host has degree at least $\alpha n$. Odd-cycle blowups give a lower obstruction of order $\Omega(\alpha^{-1})$. The one-cycle case implies Hamiltonicity at degree at least $An^{5/6}$ for an absolute constant $A$.

Markdown is the source for the manuscript and the companion. Cite the preprint using [CITATION.cff](CITATION.cff). [Complete edition ZIP](https://github.com/jtraverso/exact-spanning-partitions/raw/refs/heads/main/archives/dense-vt-spanning-partitions-preprint-1.0.zip)
