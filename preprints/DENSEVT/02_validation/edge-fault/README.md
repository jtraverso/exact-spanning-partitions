# Edge faults at one vertex

This supplement checks the edge-fault alternative in the fault-budget remark. It works over the vertex and edge sets used by the main development, including its ordered representatives of undirected edges. The three declarations are in `DenseVTSpanning`.

| Declaration | Content |
|---|---|
| `failedStar_card` | The failed undirected star at a vertex $x$ has exactly $d_G(x)$ edges. Its increasing edge representatives correspond bijectively to the neighbors of $x$. |
| `failedStar_blocks_routes` | When $x$ survives but every edge at $x$ fails, a physical partition with all component orders at least two is impossible. |
| `review_linear_edge_fault_obstruction` | For every density in the stated range and all thresholds $L,N$, an odd-cycle blowup with $n=qs$ and degree $2s$ admits a compatible one-cycle request that fails after all $2s$ edges at $x$ are deleted. All vertices remain. Its fraction of failed edges measured against host order is $2s/n=2/q$. |

The quantitative theorem uses the vertex-fault construction already checked in version 1.2 to obtain the same host and its exact degree. The proof supplies a fresh request of order $n$ and an explicit spanning edge-fault graph. The partition-free budget implication in `review_global_fault_budget` from the main audit applies to the resulting edge count for every admissible partition.

## Reproduction

Use the `formal/` directory from the main Lean project supplied with this edition. Copy `SL_EdgeFaultRemark.lean` there and run these commands from that directory.

```sh
lake exe cache get
lake build SL_ReviewFaultObstruction
lake env lean SL_EdgeFaultRemark.lean > edge-fault-axioms.txt
python3 check_axioms.py SL_EdgeFaultRemark.lean edge-fault-axioms.txt
```

The run at `d0c3a94b5c5747c65d00c4346bdefd26d2fc4651` used Lean 4.35.0 and the original Mathlib pin. The transcript and toolchain record are the exact files extracted from the successful job artifact. `run.json` records its digest and the Git identities of the source and workflow. [Kernel run](https://github.com/jtraverso/combinatorics-graph-theory-papers/actions/runs/47082015414) · [Checked source](https://github.com/jtraverso/combinatorics-graph-theory-papers/blob/d0c3a94b5c5747c65d00c4346bdefd26d2fc4651/private-drafts/dense-vt-spanning-linkage/review-examples/SL_EdgeFaultRemark.lean)
