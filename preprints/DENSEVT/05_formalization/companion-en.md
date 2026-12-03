# Formal companion to Exact spanning path and cycle partitions in dense vertex-transitive graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · ORCID [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Preprint 1.0 · December 3, 2026  
DOI <https://doi.org/10.5281/zenodo.24787861>  
<https://github.com/jtraverso/exact-spanning-partitions>

## Abstract

The manuscript and this companion share a quantitative statement about a finite connected vertex-transitive host. Its witnesses list the vertices in each requested component, check each edge against the surviving graph and account for the entire surviving vertex set. A cycle witness includes the closing edge. Distances between marks count edges.

[Download the complete Lean project](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/05_formalization/SL-A13-X06-Lean-v1.3.zip) · [Read the manuscript](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/01_manuscript/dense-vt-spanning-partitions-en.pdf) · [Internal audit](https://github.com/jtraverso/exact-spanning-partitions/blob/main/publication/AUDIT.md)

## Correspondence with the paper

All declarations below are in the namespace `DenseVTSpanning`. The axiom audit lists the fifteen names individually. The independent challenge file states the same claims against its own specification. The solution module and the challenge module have disjoint project import closures.

- `e12d_proof` — Theorem 2.1. The preselected partition supports every compatible ordinary request.
- `e17_proof` — Theorem 2.2. The prescribed branch vertices and edge lengths give a spanning subdivision.
- `e18Upper_proof` — Theorems 2.1 and 2.2. The two conclusions share a partition, with the sixth-power order and cubic fault bounds.
- `e18Lower_proof` — Proposition 2.3. Arbitrarily large odd-cycle blowups rule out smaller universal orders.
- `x06_anchored` — Corollary 2.4. All prescribed marked cycles and remaining components coexist.
- `anchorPhysical_exact_gaps` — Corollary 2.4. Consecutive marks are at the requested cyclic edge distances, including a full circuit for one mark.
- `x06_short_odd_gaps_impossible` — §9.2. An odd gap shorter than the odd base cycle is impossible between two marks in one fiber.
- `one_spanning_cycle_of_routes` — §9.3. A single spanning cycle request yields an actual Hamilton cycle.
- `slA13_hamiltonian_five_sixths` — Corollary 2.5. The degree bound implies mathlib's `SimpleGraph.IsHamiltonian` above an absolute host order.
- `review_global_fault_budget` — Corollary 2.6. Counting each failed edge once controls the partition-dependent budget, including any charge for roots.
- `review_uniform` — Theorems 2.1 and 2.2, Corollaries 2.4, 2.7 and 2.8. Routes, subdivisions, marks, a prescribed spanning path and prescribed cycle factors have a common partition and constants. For Corollaries 2.7 and 2.8 this declaration gives sufficiency. Necessity follows by counting the vertices in each part along the alternating components.
- `review_hamiltonian_all_orders` — Corollary 2.5. An absolute degree coefficient absorbs the finite host-order cutoff.
- `review_isolated_survivor_obstruction` — Observation 8.1 (vertex faults). A surviving isolated vertex prevents a physical spanning cycle.
- `review_neighborhood_cycle_obstruction` — Observation 8.1 (vertex faults). Deleting a full neighborhood gives a compatible one-cycle request with no realization under the stated nonbipartite and size assumptions.
- `review_linear_fault_obstruction` — Observation 8.1 (vertex faults). For every density in the stated range and both requested thresholds, one obtains a blowup with the asserted degree and failed neighborhood.

In the quantitative interface `E18Upper`, the constants bound both integer thresholds from above after multiplication by the sixth power of the density. Raising both thresholds to the common rounded upper bound gives the presentation in §2. The appendix reproduces the original interface verbatim. The stronger `ReviewUniform` supplies a common witness also for the marked and one-component requests. The table of concrete parameter losses in §4.3 explains the written proof. 

## Author's earlier work

The directed ladder switch is an identifiable point of mathematical reuse. The earlier collection gives a switch on one ladder. Here disjoint switched intervals are joined on a spanning cycle and used to absorb residual paths. Compare `Ladder.absorb_into_rung_cycle` with `ladder_switch_spanning_cycle` and `simultaneous_ladder_switch` in the present `SL_LadderSwitch.lean`. Fixed-fraction sampling in the same earlier collection supplies a precedent for robust sampling. The present exact-size estimates and associated degree bounds are proved in the distributed sources. [Versioned Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-11-22-000032&version=1) · [Earlier switch](https://github.com/jtraverso/overfull-criteria/blob/ce7f10c99acd753956f214fa93f1b9f48ecba654/OverfullWork/DirectedLadderAbsorption.lean#L58)

The author gave a formal Lean proof of the Hamilton-cycle existence part of the fixed-density theorem of Christofides, Hladký and Máthé [24]. Its source imports the author's robust-expander collection. The present proof has its own local modules and mathlib dependency. The new density-uniform argument and the specialization to a single cycle appear in the present package. [Earlier formalization](https://github.com/jtraverso/dense-vertex-transitive-hamiltonicity/tree/ec4ba5d3c380d73889c17dfc35a397427718756b) · [Bibliographic and provenance checks](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/02_validation/references-and-priority.md)

## Reproduction

The complete archive contains the stable Lean 4.35.0 toolchain pin, the dependency lock file and its mathlib revision, all the local proof modules, the pinned statements, the checker, and instructions for the kernel and Comparator runs. Compare the archive digest with the release manifest before extraction. [SHA-256 manifest](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/04_integrity/SHA256SUMS)

## Verification record

The illustrative matching cut in Corollary 2.6 has an additional, standalone Mathlib proof of the properties of the clique prism. [Example and verification](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/02_validation/connector-prism/README.md)

The archived kernel and Comparator runs cover source revision `16979196fd60`. Lean reported the axioms of all fifteen main declarations. Comparator matched the independent statements against the solution, and Nanoda checked the exported proofs. The source archive includes the statements, proof modules, and transcripts. The official repository also records a fresh Lean run on the pinned sources. [Verification evidence](https://github.com/jtraverso/exact-spanning-partitions/tree/main/preprints/DENSEVT/02_validation/lean)


### Edge deletions in Observation 8.1

| Declaration in `DenseVTSpanning` | Conclusion |
|---|---|
| `failedStar_card` | The star deleted at a vertex has as many distinct undirected edges as the vertex has neighbors. |
| `failedStar_blocks_routes` | A surviving vertex with every incident edge deleted prevents a physical spanning partition into components of order at least two. |
| `review_linear_edge_fault_obstruction` | The odd-cycle blowups admit a compatible one-cycle request of arbitrarily large order and an obstructing edge star of size $2s$ on $qs$ vertices, with no vertex deletions. |

These three declarations have a separate stable-kernel and axiom check. The written proof computes the charge of the star for every admissible partition. The fifteen main declarations above are the scope of the independent statement comparison. [Verified supplementary run and reproducible sources](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/02_validation/edge-fault/README.md)

The proof of §7.3 uses `disjoint_surviving_connectors` to choose connectors. The declaration `connector_incidences_of_type_load` bounds their load in each cell. [Proof review and source locations](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/02_validation/routing-review.md)

The manuscript presents admissibility on the physical block. Section 3.2 proves the equivalence with `SameLift` reachability in the pinned `Admissible` predicate. The auxiliary check for the failed star verifies its cardinality and the exclusion of a spanning partition when a surviving vertex is isolated. The equality of the partition-dependent charge with the degree of the center is the incidence count in Observation 8.1. Mader’s theorem is cited as external context. [Definition comparison](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/02_validation/technical-proof-audit.md) · [Historical numbering](https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/02_validation/result-numbering.md)
