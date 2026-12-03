# Internal audit · Preprint 1.0

The starting manuscript was the verified 29-page review edition 1.4 at source revision `3225d778894adb63887879c0071cb5fa76b39cd7`. All 42 entries of the review distribution's SHA-256 manifest were checked before editing.

| Check | Status | Evidence |
|---|---|---|
| Mathematical content | PASS | After the documented notation substitutions, all 53 displayed formulas, the Lean block in Appendix C, and the numbered theorem, lemma, corollary, proposition and observation list match the review. The only changes to mathematical notation are the scoped substitutions described below. |
| English and Spanish | PASS | Both editions contain the same displays, inline mathematical formulas, Lean declarations and bibliography numbering. The Spanish figure labels were regenerated from the same drawing sources. |
| Typesetting | PASS | Each TeX and PDF file was rebuilt twice from clean temporary directories. All eight outputs matched byte for byte. The manuscripts have 30 pages in English and 32 in Spanish. Each companion has three pages. Both companions and manuscripts were rendered in A4, and the PDF links to the repository, companion and Mader citation were checked. |
| Mader citation | PASS | Satz 6 appears on p. 28 and states that the edge connectivity of a connected vertex-transitive graph of positive degree equals its degree. [Digitized page](https://gdz.sub.uni-goettingen.de/fulltext/PPN235181684_0191/00000034?_format=xml) · [Publisher record](https://doi.org/10.1007/BF01433466) |
| Pinned proof archive | PASS | The original archive checksum, all 284 internal digests, the pinned source blob IDs, the statement separation and the original Lean, Comparator and Nanoda transcripts were verified. |
| Archived GitHub kernel build | PASS | Lean recompiled the sources and checked 15 main, two prism and three edge-fault declarations. Private build 47118078748. [Axiom reports](../preprints/DENSEVT/02_validation/lean/official-run-47118078748) |
| Archived Windows freeze | PASS | Eight modules containing the 15 main declarations were recompiled from the frozen sources with Lean 4.35.0 and the installed Mathlib. Auxiliary project modules came from the project cache from private build 47121140158. All 20 declarations passed the local axiom check, including both supplementary proofs. [Workstation reports](../preprints/DENSEVT/02_validation/lean/windows-freeze) |

In §6.2 the cycle length now uses `ℓ`, leaving `s` for the sample size, and the cutoff now uses `k₀`, leaving `k` for the number of cycles in Corollary 2.8. In §6.3 the ladder parameter now uses `q`, leaving `h` for the quantity in Lemma 5.1 and Appendix B. The proof of §6.2 states the Hall step and the cycle-opening step in separate paragraphs. In §6 the rectangle density uses β; b remains the block index in §7. Both manuscripts use the spelling Nanoda. The acknowledgments are retained. Both manuscripts include the author's updated disclosure.

The archive keeps its original filename and provenance. The companion distinguishes the 15 independently matched declarations from the two prism declarations and the three edge-fault declarations. Its reproduction instructions point to the root of the archive, which records the stable pins. Some records within the archive also describe earlier stages of the formalization.

[Technical proof audit inherited from review](../preprints/DENSEVT/02_validation/technical-proof-audit.md) · [Reproduction instructions](../preprints/DENSEVT/03_reproducibility/README.md)


## Checks for the official edition

The two language editions cite 32 sources. Sections 1 and 9.3 distinguish the Cayley theorem verified by Zhang from the announcement for general vertex-transitive graphs. Section 2 identifies the extra cut property of the selected partition. Sections 4.2 and 8.1 specify the balancing step and the order of the constants. Both companions identify the sufficiency direction of the formal corollaries.

References [28], [30], and [31] distinguish the original posting from later arXiv versions where the year changed. Reference [32] gives the year of the registered result. Both editions identify the seven authors of the general announcement [1]. The Spanish title specifies that the orders of the paths and cycles are prescribed.

The distribution was assembled in an empty repository. Two archived Windows transcripts have been normalized to paths relative to the proof project. The diagnostic locations, warnings, theorem names, and axiom lists are retained. Historical build identities refer to their original runs. The pinned proof archive is unchanged. Its README uses the statement numbering of that proof snapshot; the current correspondence is in the bilingual companion.

The PDFs were rendered page by page and checked for page size, margins and link destinations. The edition and its nested archives were checked for workstation paths, including PDF text, metadata and link targets. The DOI for the edition is 10.5281/zenodo.24787861.
