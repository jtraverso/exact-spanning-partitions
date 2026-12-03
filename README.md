# Exact spanning path and cycle partitions in dense vertex-transitive graphs

Palomar submission project for Juan Pablo Traverso Gianini's [Preprint 1.0](https://doi.org/10.5281/zenodo.24787861). [alphaXiv](https://www.alphaxiv.org/abs/2612.spanning-path-cycle-partitions) · [Published Lean archive and companions](https://github.com/jtraverso/exact-spanning-partitions/tree/v1.0/preprints/DENSEVT/05_formalization)

For a fixed lower bound on density, one may prescribe linearly many component orders and both ends of every path. The host partition is chosen before any vertices or edges are removed. Faulty vertices count individually, as do faulty edges outside the cores. Inside the cores the charge is the maximum degree of the faulty edges. The sum of the component orders equals the number of surviving vertices. In the bipartite case the endpoints determine the necessary parities and must account for the imbalance of the surviving parts.

The project comes from the published archive, SHA-256 `6f309605ec19efab93e35f3ee719eabf32df12647f5e09934c981204ccd4823e`, using its own staging script. For registry intake the definitions and statements have been placed in a single Challenge importing Mathlib. The solution retains the separate import closure from the archive. Lean and Mathlib are pinned in the toolchain and manifest. Comparator checks the same fifteen declarations as the published archive.

## Statements of record

- `DenseVTSpanning.e12d_proof` — Theorem 2.1. The preselected partition supports every compatible ordinary request.
- `DenseVTSpanning.e17_proof` — Theorem 2.2. The prescribed branch vertices and edge lengths give a spanning subdivision.
- `DenseVTSpanning.e18Upper_proof` — Theorems 2.1 and 2.2. The two conclusions share a partition, with the sixth-power order and cubic fault bounds.
- `DenseVTSpanning.e18Lower_proof` — Proposition 2.3. Arbitrarily large odd-cycle blowups rule out smaller universal orders.
- `DenseVTSpanning.x06_anchored` — Corollary 2.4. All prescribed marked cycles and remaining components coexist.
- `DenseVTSpanning.anchorPhysical_exact_gaps` — Corollary 2.4. Consecutive marks are at the requested cyclic edge distances, including a full circuit for one mark.
- `DenseVTSpanning.x06_short_odd_gaps_impossible` — §9.2. An odd gap shorter than the odd base cycle is impossible between two marks in one fiber.
- `DenseVTSpanning.one_spanning_cycle_of_routes` — §9.3. A single spanning cycle request yields an actual Hamilton cycle.
- `DenseVTSpanning.slA13_hamiltonian_five_sixths` — Corollary 2.5. The degree bound implies mathlib's `SimpleGraph.IsHamiltonian` above an absolute host order.
- `DenseVTSpanning.review_global_fault_budget` — Corollary 2.6. Counting each failed edge once controls the partition-dependent budget, including any charge for roots.
- `DenseVTSpanning.review_uniform` — Theorems 2.1 and 2.2, Corollaries 2.4, 2.7 and 2.8. Routes, subdivisions, marks, a prescribed spanning path and prescribed cycle factors have a common partition and constants. For Corollaries 2.7 and 2.8 this declaration gives sufficiency. Necessity follows by counting the vertices in each part along the alternating components.
- `DenseVTSpanning.review_hamiltonian_all_orders` — Corollary 2.5. An absolute degree coefficient absorbs the finite host-order cutoff.
- `DenseVTSpanning.review_isolated_survivor_obstruction` — Observation 8.1 (vertex faults). A surviving isolated vertex prevents a physical spanning cycle.
- `DenseVTSpanning.review_neighborhood_cycle_obstruction` — Observation 8.1 (vertex faults). Deleting a full neighborhood gives a compatible one-cycle request with no realization under the stated nonbipartite and size assumptions.
- `DenseVTSpanning.review_linear_fault_obstruction` — Observation 8.1 (vertex faults). For every density in the stated range and both requested thresholds, one obtains a blowup with the asserted degree and failed neighborhood.
