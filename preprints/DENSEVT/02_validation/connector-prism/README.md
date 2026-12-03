# A matching cut between two cliques

The example following Corollary 2.1 has vertex set `Fin m × Bool`. The two values of the Boolean coordinate label the cliques. The edge at fixed first coordinate connects the two copies of that vertex, giving a perfect matching. The proof identifies the residual adjacency relation explicitly. A surviving walk preserves its Boolean coordinate at every step, so no walk joins the two copies of a vertex after the matching is removed.

| Declaration | Statement |
|---|---|
| `ConnectorPrism.surviving_adj` | Two vertices remain adjacent precisely when they have the same second coordinate and distinct first coordinates. |
| `ConnectorPrism.clique_prism_example` | For each integer $m\ge3$, the prism has $2m$ vertices and is connected, vertex-transitive and $m$-regular. The matching is a spanning subgraph of degree one. Its removal disconnects the graph. |

The example imports only Mathlib. The pinned Lean toolchain and Mathlib dependency are shared with the main formalization. The example has its own axiom report, independent of the fifteen F12 statements. To rerun the check, extract the formalization ZIP, enter its `formal` folder, and set `example` to the absolute path to this validation folder.

```sh
lake exe cache get
lake env lean "$example/ConnectorPrism.lean" > prism.txt
python3 check_axioms.py "$example/ConnectorPrism.lean" prism.txt
```

Both declarations passed the Lean kernel audit at commit `4a927da3010faa113b222995e959c16cdf77ea98`. The two reports use only `propext`, `Classical.choice` and `Quot.sound`. The verbatim output in `prism.txt` also preserves three nonfatal linter messages about simplification and renamed Lean lemmas. The run record gives the artifact digest, file hashes and source blob IDs. [Private CI run 47065314556](https://github.com/jtraverso/combinatorics-graph-theory-papers/actions/runs/47065314556)
