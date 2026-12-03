# Research and verification provenance

**Manuscript:** *Exact spanning path and cycle partitions in dense vertex-transitive graphs*, Juan Pablo Traverso Gianini, Preprint 1.0.

| Evidence | Scope |
|---|---|
| [Version 1.0](https://github.com/jtraverso/combinatorics-graph-theory-papers/tree/65b7ed91be641fb310c97e93fdb0dbe800cee4b4/private-drafts/dense-vt-spanning-linkage/edition-1.0) | First private author edition combining the path and cycle partitions, rooted subdivisions, marked gaps and the five-sixths corollary. |
| [F03 independent comparison](https://github.com/jtraverso/combinatorics-graph-theory-papers/actions/runs/46824345558) | Original four frozen assertions. The proof archive includes the F03 transcript and sources. |
| [First-edition kernel audit](https://github.com/jtraverso/combinatorics-graph-theory-papers/actions/runs/47052525545) | Nine first-edition declarations, checked at 27f05d6fa147f78cd82c755c6ad007a63ce7ae45 on the earlier release-candidate toolchain. |
| [Reference and priority comparisons](references-and-priority.md) | The comparisons are checked against named results, source versions and the hypotheses relevant to this manuscript. The two earlier author formalizations are distinguished by project and scope. |
| [Written-proof checks](technical-proof-audit.md) | Local restrictions and sampling losses, prefactor extensions, integral allocation across the quotient and final assembly. |
| [Matching-cut example](connector-prism/README.md) | Exact degree, vertex-transitivity and the two residual cliques in the example following Corollary 2.6. This source has its own pinned run. |
| [Proof-source identity](formal-source-provenance.json) | Repository revision and Git object ID for every source file and workflow copied from the main proof snapshot. These objects can be compared with a checkout of the named repository. |

The stable proof sources retained from version 1.2 use Lean 4.35.0 and a pinned Mathlib dependency. Its F12 configuration identifies the individual statements compared with the independent statement export. For this comparison, the staged solution collects its interface definitions directly from its own graph, anchor and corollary modules. The challenge file retains its separate, frozen statements. Each side has a disjoint local import tree. The human-readable arguments and the source-level proofs use different orders of construction. The technical review describes the bounds used in the written argument. Mechanical verification, literature comparison, and external human review are distinct forms of evidence.


## Earlier author formalizations

The separate registrations for [23] and [24] are given in the manuscript bibliography.

The author's earlier Lovász local lemma entry states finite general and symmetric local lemmas with ordinary independence of nonneighbors. The probability space used in Section 5 is a random injection. The negative-dependency assertion there is Lu and Székely [8, Theorem 1], followed by the asymmetric local lemma [8, Lemma 3]. [Earlier registered result](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-20-000004&version=1) · [Source description](https://github.com/jtraverso/palomar-formalizations/blob/315cb3eafe340ecc3b21828e8de53c1aef0d7e36/details/probabilistic-methods-and-random-graphs.md#the-lov%C3%A1sz-local-lemma-and-two-applications) · [Lu and Székely](https://doi.org/10.37236/981)

## Independent statement comparison

An initial run on source `46c2a44c02cd0726f83cc2659b4fa8f08290bc94` compiled all fifteen solutions, then detected a difference between the exported constant definitions. The diagnostic found that Lean gave different internal names to an auxiliary proof for the numeral 2 and to a generated pattern matcher on `Option`. For the final comparison, the solution's declarations are collected from its own original source and elaborated in the same order as the separately frozen mathematical interface. The challenge file's SHA-256 remained `57f0676a0d31a93a4777016e64e67d45cb50c7add7a7682bc053c16062f7656d`. The staging check identifies two local modules in the challenge and 229 in the solution, with no shared local imports. [Initial comparison](https://github.com/jtraverso/combinatorics-graph-theory-papers/actions/runs/47064946518) · [Diagnostic](https://github.com/jtraverso/combinatorics-graph-theory-papers/actions/runs/47068127939)


## Changes in version 1.3

The fifteen pinned statements use the original stable proof snapshot. The clique-prism supplement retains its separate checked revision. Observation 8.1 adds an edge-fault construction on the same hosts used for the vertex-fault example. Its three additional declarations have their own source, workflow and kernel transcript. The mathematical identity for the core/connector split of a failed star is recorded in the written-proof audit. [Edge-fault source and evidence](edge-fault/README.md) · [Written arguments](technical-proof-audit.md)

The earlier ladder proof [23] is cited where the simultaneous construction is used, in §6.3. The rungs occupy disjoint intervals of the base cycle. Rungs of one ladder may be interleaved with those of another. Reference [24] supplies a formal proof of the Hamilton-cycle existence part of the earlier fixed-density theorem.

## Version 1.3.1

The manuscript revision follows the local-incidence selection already present in the stable proof project. Its formal archive and run records have the same hashes as version 1.3. [Routing and rotation review](routing-review.md)

## Version 1.4

Reference [25] is an external result used to delimit disconnection examples in the open questions. The equivalence between the intrinsic definition in §2 and the pinned reachability condition is proved in the text. The new numbering is mapped to the historical audit by the [result concordance](result-numbering.md).
