# Exact spanning path and cycle partitions in dense vertex-transitive graphs

**Juan Pablo Traverso Gianini**  
Independent researcher, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com) · ORCID [0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

Preprint 1.0 · December 3, 2026  
DOI <https://doi.org/10.5281/zenodo.24787861>  
<https://github.com/jtraverso/exact-spanning-partitions>

## Abstract

Let $G$ be a connected vertex-transitive graph of order $n$ and degree $d\ge\alpha n$, where $0<\alpha\le1/2$. We partition the vertices that survive vertex and edge deletions into paths and cycles of prescribed orders, with both ends of every path specified. For absolute constants $C,c>0$, component orders of at least $C\alpha^{-6}$ suffice when the combined cost of the faults is at most $c\alpha^3n$. One block partition, chosen before the faults and the requests, determines this cost. In a bipartite graph the necessary parity and balance conditions suffice. At fixed density the partition can have linearly many components. The same construction gives spanning subdivisions with prescribed roots and replacement lengths, and allows marked cycles with prescribed distances to coexist with paths having prescribed ends. Blowups of odd cycles show that a universal lower threshold on component order must grow at least linearly in $\alpha^{-1}$.

**Keywords.** Vertex-transitive graphs, spanning path and cycle partitions, Hamilton cycles, prescribed lengths, fault tolerance.

**2020 Mathematics Subject Classification.** Primary 05C38. Secondary 05C25, 05C45, 05C70.

## 1. Introduction

Christofides, Hladký, and Máthé proved that every sufficiently large connected vertex-transitive graph of fixed positive density contains a Hamilton cycle [2]. We ask for a spanning collection of paths and cycles whose orders are specified individually, together with both endpoints of every path. At fixed density the number of components can grow linearly with the order of the graph, even when their prescribed orders differ. Their invariant partition and spanning linkage theorems [2, Theorems 8 and 25] are direct precedents for the roles of blocks and prescribed ends here.

Bipartite graphs explain the two compatibility conditions in the main theorem. A path whose ends lie in the same part uses one more vertex in that part than in the other. A path with opposite ends uses the same number in each part, as does an even cycle. Each path must therefore have the correct parity, and the contributions of all paths together must account for the imbalance of the two surviving parts. Theorem 2.1 shows that these conditions suffice once all component orders exceed a threshold depending only on the density. The theorem also allows faults. Inside the cores of a fixed partition we bound the number of lost edges at each vertex. Outside those cores we count deleted edges individually. The same partition works for every admissible choice of faults and requests.

The density dependence enters at two different points in the proof. In the worst case of a single core, a sample of order $O(\alpha^{-4}\log(4/\alpha))$ already inherits the required edge counts and degrees. The larger scale $O(\alpha^{-6})$ enters when we join prescribed pairs inside the sample and cover every unused vertex. Section 8 gives the calculation for any number of cores. Improving the sampling bound alone would leave this second requirement in place. Proposition 2.3 gives examples requiring a component order greater than $2/\alpha-2$ for $0<\alpha\le 2/5$. These two bounds leave the asymptotic order of the optimal threshold undetermined.

Lovász asked whether every connected vertex-transitive graph has a Hamilton path. For the length of a single cycle, the successive bounds $\Omega(n^{13/21})$ [11], $n^{2/3-o(1)}$ [12], and $n^{1-o(1)}$ lead to a linear lower bound [14]. Li and Methuku [13] and, independently, Bucić, Christoph, Pokrovskiy and Steiner [32] obtained the nearly linear bound. For Cayley graphs the Hamiltonicity theorem of Bedert and coauthors [10] was followed by a proof at degree $C(\log n)^{13}/\log\log n$ [27]. Bradač, Bucić, Christoph, Hunter, Janzer, Müyesser and Sudakov announce a polylogarithmic extension to general vertex-transitive graphs [1]. Christoph, Hunter and Sudakov prove almost-spanning coverage and discuss Hamiltonicity in [3]. Section 9.3 derives the one-cycle consequence of our component-order bound.

Expansion gives another route to Hamiltonicity. Kühn, Osthus and Treglown prove it for sufficiently large robust outexpanders with linear minimum semidegree [17]. Draganić and coauthors give a global expansion criterion [15], while Müyesser gives a spectral criterion for regular graphs [16]. In a dense vertex-transitive graph, the expansion needed for a linkage can be confined to proper blocks. Kühn, Lo, Osthus and Staden obtain robust components and spanning linkage results for dense regular graphs [18]. Gruslys and Letzter partition dense regular graphs into few cycles [19]. Theorem 2.1 prescribes the individual orders, component types and path endpoints and uses every surviving vertex.

Two exact spanning results clarify the range of permitted requests. DeBiasio prescribes both ends, orders and orientations of spanning linkage paths in a robust outexpander [4, Theorem 1.5]. His parameters satisfy $k\le\beta^{-2}$ and $\min_i\ell_i\ge\beta^{-1}$. Wang, Wei and Yan prescribe roots and replacement lengths in a robustly expanding digraph [9, Theorem 1.1]. Their formulation with linearly many replacement paths restricts the total number of interior vertices assigned to short paths [9, Theorem 4.2]. At fixed density, Theorem 2.1 permits linearly many paths of bounded prescribed orders, including in hosts with several blocks. The injection of branch vertices and the individual replacement lengths in Theorem 2.2 also have a precedent in the fixed-target degree-sum theorem of Coll, Magnant and Salehi Nowbandegani [22, Theorem 2]. Pavez-Signé embeds spanning subdivisions of regular target graphs in hosts with minimum degree asymptotically half their order [20]. For further degree conditions on spanning subdivisions and on subdivisions with prescribed lengths, see Cheng, Wang and Yan [30] and Wang and Wei [31].

Sárközy and Selkow [21] obtain approximate distances on a Hamilton cycle, with the order of the marks chosen as part of the conclusion. Faudree and Gould [5] give exact distances for the first $k-1$ gaps between $k$ given vertices. Gould, Magnant and Salehi Nowbandegani [29, Theorem 5] and Cheng, Wang and Yan [28, Corollary 1.7] give exact prescriptions on one Hamilton cycle under degree hypotheses. In Corollary 2.4 the marks and their cyclic order may be prescribed on several cycles at once. These cycles and the paths with prescribed ends together cover the surviving vertices.

The proof of Theorem 2.1 starts with the invariant cut estimate in Appendix A. Section 3.3 shows how the stronger cut bound of Christoph, Hunter and Sudakov [3] improves the local estimate when there are several blocks, while leaving the one-block exponent unchanged. We project the blocks of the bipartite double cover to the host and bound the number of edges in each of a family of rectangles. Lemma 5.1 carries these bounds to a sample of the required size. Lemma 6.1 joins prescribed pairs inside that sample and covers every unused vertex. Section 7 distributes the vertices and the edges between blocks among the components. Section 8 then checks that a single choice of constants suffices.

## 2. Statements

Throughout, a host is a finite simple connected vertex-transitive graph $G$ of order $n$ and degree $d\ge\alpha n$, with $0<\alpha\le 1/2$. An *order* counts vertices. A path length, a replacement length, and a distance along a cycle all count edges. The constants below are independent of the density, the order, the number of components, and the graph to be subdivided.

An *admissible partition* of $V(G)$ satisfies the following conditions.

1. There are $1\le r\le2/\alpha$ nonempty blocks. Every automorphism permutes the blocks, so transitivity gives them equal orders.
2. All blocks have one of two types. In the *ordinary* case, the core edge set $E_0$ comprises the edges internal to blocks. In the *paired* case, each block has two cells of equal order. Every automorphism carries these cells to the two cells of the image block, possibly interchanging them. Its core edges join opposite cells of the same block.
3. Every vertex has the same positive core degree $d_*\ge\alpha n/2$. In an ordinary block the induced graph is connected and nonbipartite. In a paired block the spanning bipartite graph formed by its core edges is connected.

The proof uses the particular partition constructed in Section 3. Its lifted blocks satisfy the cut estimate of Appendix A, an additional property of this choice. The three conditions above alone do not imply that estimate, as the clique prism after Corollary 2.6 illustrates. Write $E_1=E(G)\setminus E_0$. For a set $F$ of faulty vertices and a set $J\subseteq E(G)$ of faulty edges, put

$$
 f=|F|,\qquad j_c=\Delta(J\cap E_0),\qquad j_q=|J\cap E_1|.
$$
Here the maximum degree of an empty edge set is zero. If $G$ is bipartite, choose signs $\sigma(v)\in\{-1,1\}$ on its two parts and write $\Delta_F=\sum_{v\notin F}\sigma(v)$.

**Theorem 2.1 (exact spanning path and cycle partitions).** There exist absolute constants $C,c>0$ with the following property. Set
$$
 L=\lceil C\alpha^{-6}\rceil\ge 3,\qquad \varepsilon=c\alpha^3.
$$
Every host of order $n\ge L$ admits an admissible partition, chosen before all faults and requests, with the following property. Suppose $f+j_c+j_q\le\varepsilon n$. For each of $t\ge1$ components specify a path or a cycle of order $\ell_i\ge L$, where $\sum_i\ell_i=n-f$. For each path prescribe two distinct surviving endpoints, with all path endpoints distinct across components. If $G$ is bipartite, impose the following conditions.

- Every cycle has even order. A path has even order exactly when its endpoints have opposite signs.
- The sum of the signs of all prescribed path endpoints equals $2\Delta_F$.

Then the surviving vertices admit a partition into the requested simple paths and cycles using surviving edges. In a nonbipartite graph the order and endpoint prescriptions above are unrestricted by parity or balance. In the bipartite case, necessity follows by summing the signs along each alternating component.

A nonempty request already forces $n\ge n-f\ge L$. The explicit host bound records when the partition is selected, before any request is given.

**Theorem 2.2 (rooted spanning subdivisions).** Use the partition of Theorem 2.1. Let $H$ be a finite simple graph with at least one edge and let $\varphi$ inject its vertices into $V(G)\setminus F$. Suppose $f+|V(H)|+j_c+j_q\le\varepsilon n$ and prescribe an edge length $\lambda_e\ge L+1$ for every $e\in E(H)$, with
$$
 \sum_{e\in E(H)}(\lambda_e-1)=n-f-|V(H)|.
$$
In a bipartite host, require $\lambda_{uv}$ to be even exactly when the two roots $\varphi(u)$ and $\varphi(v)$ have the same sign, and suppose
$$
 \sum_{v\in V(H)}(\deg_H(v)-2)\,\sigma(\varphi(v))=-2\Delta_F.
$$
Then the surviving graph contains a spanning subdivision of $H$ with these roots and replacement lengths. Isolated roots are included. The constants and the preselected partition are the same as in Theorem 2.1.

**Proposition 2.3 (lower obstruction).** Fix $0<\alpha\le2/5$ and an integer $L_0\le2/\alpha-2$. There are arbitrarily large nonbipartite hosts of density at least $\alpha$ for which the following request fails. It prescribes a path between two specified vertices and a cycle on the remaining vertices. Both prescribed orders are at least $L_0$, and there are no faults.

**Corollary 2.4 (marked cycles with exact gaps).** Use the constants and partition of Theorem 2.1. On each cycle $i$ chosen to carry marks, prescribe $k_i\ge1$ distinct surviving vertices $w_1,\ldots,w_{k_i}$ in a specified cyclic order. All marks and path endpoints are distinct across the entire request. On each marked cycle prescribe edge distances $g_1,\ldots,g_{k_i}\ge L$ summing to its order. In a bipartite host $g_j$ must be even exactly when $w_j$ and $w_{j+1}$ are in the same part, with indices read cyclically. The original conditions on paths and unmarked cycles remain in force. One spanning partition realizes all requests and distances. For a single mark the gap is the full circuit. Faults are measured on the preselected partition of Theorem 2.1.

**Corollary 2.5 (Hamiltonicity).** There is an absolute constant $A>0$ such that every connected vertex-transitive graph of positive order $n$ and degree $d\ge A n^{5/6}$ has a Hamilton cycle.

### 2.1. Immediate consequences

**Corollary 2.6 (counting all faulty edges).** In Theorem 2.1 and Corollary 2.4 it suffices to assume $|F|+|J|\le\varepsilon n$. For Theorem 2.2 the corresponding condition is $|F|+|V(H)|+|J|\le\varepsilon n$. Both conditions can be checked without knowing the partition.

*Proof.* Write $J_0=J\cap E_0$ and $J_1=J\cap E_1$. Each edge at a fixed vertex contributes a distinct member of $J_0$, so $\Delta(J_0)+|J_1|\le|J_0|+|J_1|=|J|$. Substitution gives the relevant budget with the same constant. $\square$

A bound on the maximum degree of *all* faulty edges would behave differently. Take two cliques of order $m\ge3$ and join corresponding vertices by a perfect matching. The resulting vertex-transitive graph $K_m\square K_2$ has degree $m$ on $2m$ vertices. Removing that matching costs just one edge per vertex but separates the cliques. This illustrates why a linkage theorem must control the total loss on sparse connections between dense parts.

**Corollary 2.7 (spanning paths with prescribed ends).** Under the fault hypothesis of Theorem 2.1, let $a,b$ be distinct surviving vertices and let $n-f\ge L$. In a nonbipartite host there is a spanning $a,b$-path in the surviving graph. In a bipartite host such a path exists exactly when $\sigma(a)+\sigma(b)=2\Delta_F$. In particular, a balanced survivor set is Hamilton-laceable between the two parts.

*Proof.* Request a single path of order $n-f$. The sign sum gives the endpoint condition. The difference of the two surviving part sizes has the same parity as their sum. If the ends have opposite signs, the difference is zero and the requested order is even. If they have the same sign, the difference is $1$ or $-1$ and the order is odd. Thus the path also has the required parity. Conversely, summing the signs along an alternating path gives the stated identity. $\square$

**Corollary 2.8 (cycle factors of prescribed orders).** Under the same fault hypothesis let $\ell_1,\ldots,\ell_k\ge L$, with $k\ge1$ and $\sum_i\ell_i=n-f$. There is a spanning $2$-factor with cycle orders $\ell_1,\ldots,\ell_k$ in a nonbipartite host. In a bipartite host it exists exactly when every order is even and the surviving parts have equal sizes.

*Proof.* Request one cycle of each order. There are no endpoints, so in the bipartite case the sign-sum condition reads $0=2\Delta_F$. Each even cycle uses equally many vertices in the two parts, which also proves necessity. $\square$

### 2.2. Notation for the proof

| Part of the proof | Symbols | Meaning |
|---|---|---|
| Cores and restrictions (§§3–4) | $r,\ d_*,\ m$ | Number of projected blocks, degree in the core, and order of one side of the current block or pool. |
| Sampling (§5 and Appendix B) | $s,\ k_{\mathrm{w}},\ w_B(x)$ | Sample size, number of draws in a witness tuple, and normalized row mass from $x$ into a test set $B$. |
| Local linkage (§6) | $\beta,\ p,\ \Lambda$ | Rectangle density, number of prescribed endpoint pairs, and side-order scale in Lemma 6.1. |
| Routing (§7) | $i,\ b,\ h_{i,b}$ | Component index, block index, and required excess of positive over negative vertices in that layer and block. |
| Allocation (§§7.4–7.5) | $H_b^\pm,\ T_{i,b},\ s_{i,b}$ | Totals of positive and negative excesses, number of matched pairs meeting terminals, and quota of free intact pairs. |
| Marked cycles (§9.2) | $k_i,\ k_{\mathrm{tot}}$ | Number of marks on cycle $i$, and total over all marked cycles. |

## 3. Invariant cores and rectangle bounds

To choose the partition of the host, form the bipartite double cover $\widetilde G$ of $G$. Its vertices are $(v,0)$ and $(v,1)$ for $v\in V(G)$, and its edges join $(u,0)$ to $(v,1)$ whenever $uv\in E(G)$. We first find induced blocks in $\widetilde G$ with large internal degree and a lower bound on the number of edges across a cut. Projecting these blocks to $G$ determines the partition used to measure faults. The same cut bound supplies the rectangle estimates for routing inside each block.

### 3.1. A cut bound in the double cover

Christoph, Hunter, and Sudakov [3, Lemma 5.1] prove the following invariant partition theorem. In a vertex-transitive $d$-regular graph, for any fixed $0<\varepsilon_{\rm cut}\le1/4$, one can partition the vertices into induced blocks of internal degree $d_*\ge(1-\varepsilon_{\rm cut})d$. The partition is preserved by every automorphism. For each block $B$ and each $S\subseteq B$ with $|S|\le |B|/2$, its internal edge boundary has size at least $\min\{d|S|/4,\varepsilon_{\rm cut} d^2/10\}$. With $\varepsilon_{\rm cut}=1/8$ this implies
$$
 e_B(S,B\setminus S)\ \ge\ \frac d{80}\min\{d_*,|S|,|B\setminus S|\}.
$$
If the cover is disconnected, its connected components are isomorphic. Apply the theorem to one component and transport the partition to all others. Invariance under the automorphisms of the first component makes the transported partition independent of the chosen isomorphism.

Appendix A gives a direct construction with a weaker cut constant. We use its parameters below so that the dependence on the number of blocks remains explicit.

### 3.2. Projecting the blocks to the host

Figure 1 shows the two possibilities for a lifted block under the involution that interchanges the sheets.

Apply the construction of Appendix A to $\widetilde G$ with $M=2n$, $\alpha_0=\min\{d/n,1/2\}$, and $a_0=\alpha_0/2$. The lifted automorphisms of $G$, together with the sheet swap $\iota(v,j)=(v,1-j)$, act transitively. Two cover blocks with overlapping projections coincide or are interchanged by $\iota$. Indeed, over each physical vertex there are only two lifts. Since $\iota$ commutes with this transitive group, the same one of the following alternatives holds for every block.

| Type of physical block | Cover blocks over it | Core edges in $G$ | Size $m$ of one side in the cover block |
|---|---|---|---|
| Ordinary | One block fixed by $\iota$ | All edges of the induced physical block | $n/r$ |
| Paired | Two blocks interchanged by $\iota$ | Edges joining the two cells of the physical block | $n/(2r)$ |

Here $r$ is the number of physical blocks. In the ordinary case the cover block is the full double cover of the induced physical graph. The double cover of a positive-degree bipartite graph is disconnected, so an ordinary block can occur only in a nonbipartite host. In the paired case, each cover block contains one lift per physical vertex in its projection. The sheet coordinate divides its projection into two cells. The crossing graph between them is connected and regular of positive degree, so the cells have equal order. Choosing the other cover block interchanges their names. Base automorphisms preserve the cell pairs, and act transitively on the family of fine cells.

This also explains the connectivity condition in Section 2. In an ordinary block a walk lifts from a chosen sheet and changes sheets exactly when its length is odd. If the cover is connected, projecting its walks connects the base, and a walk between the two lifts of one vertex projects to a closed odd walk. Conversely, in a connected nonbipartite block a detour to an odd cycle, around it, and back gives a closed odd walk at any starting vertex. Inserting this detour reverses the parity of a walk to any destination, so both lifts of that destination are reachable. In a paired block with cells $U,V$, projection from $(U,0)\cup(V,1)$ is an isomorphism onto the crossing core. Sheet interchange gives the same isomorphism for the other lift.

![The sheet swap in two bipartite double covers. The subscript in $v_j$ identifies the sheet. In the cover of $C_3$, the involution exchanges the two lifts of each vertex within a single $6$-cycle. In the cover of $C_4$, it exchanges two $4$-cycles. Dashed arrows show the action of the involution.](figures/fig-cores.png)

Write $d_*=d_R$. The cover-block count is $R=r$ in the ordinary case and $R=2r$ in the paired case. The retained degree is at least $d-\alpha_0 n/8$, and is at most $d\le2\alpha_0 n$. Consequently
$$
 r\le\frac{2}{\alpha_0},\qquad
 \frac{\alpha_0 n}{2}\le d_*\le2\alpha_0n,\qquad
 h_R\ge c_0\frac{\alpha_0n}{\sqrt r}
$$
for an absolute $c_0>0$. This constructs the partition before any vertices, edges or endpoints have been specified.

### 3.3. From a cut to a rectangle

Take one of the regular bipartite cover blocks, with $m$ row vertices and $m$ column vertices. For a row set $X$ and a column set $Y$, put $T=X\cup(\mathrm{columns}\setminus Y)$. Regularity gives the identity
$$
 2e(X,Y)=e(T,T^{\mathrm c})-d_*(m-|X|-|Y|).
$$
Write $a=d_*/m$ and $\tau=a/K$, for a sufficiently large absolute constant $K$. When $\tau m\le |X|\le(1-\tau)m$, both sides of the cut $T$ have size at least $\tau m$, as does $d_*$. If also $|X|+|Y|\ge(1-g)m$ and $g\le h_R\tau/(2d_*)$, the identity yields
$$
 e(X,Y)\ge\frac{h_R\tau m}{4}.
$$
The same argument exchanges rows and columns. We write $R(g,\beta,\tau)$ for this two-sided assertion with lower bound $\beta m^2$. The degree estimates and the cut bound give absolute choices with
$$
 \begin{aligned}
 g&\asymp\alpha_0\sqrt r,& \beta&\asymp\alpha_0^2r^{3/2},&
 \gamma&\asymp\alpha_0r,& a_+&\asymp\alpha_0r,\\
 g^2&\le\beta\le g\le\tau,&
 \gamma m&\le d_*\le a_+m,& a_+&\le1.
 \end{aligned}
$$
Choose the constants in $\tau,\gamma$ first, with room for the fixed losses in the later arguments. For $g=c_1\alpha_0\sqrt r$ and $\beta=c_2\alpha_0^2r^{3/2}$, shrink $c_1$ and take $c_1^2\le c_2$ sufficiently small for the rectangle bound and $\beta\le g$. This is possible since $\alpha_0r\le2$. Cap the upper degree fraction $a_+$ at one. The estimates are obtained with $\alpha_0$. At the declared density $\alpha\le\alpha_0$, the component threshold can only increase and the permitted fault budget can only decrease. The retained degree is at least $d-\alpha_0 n/8\ge\alpha n/2$, so $r\le2/\alpha$.

The stronger cut bound $h=d/80$ from [3, Lemma 5.1] permits $g\asymp\alpha_0r$ and $\beta\asymp(\alpha_0r)^2$ in the same identity. This gives a sample-size bound of order $(\alpha_0r)^{-4}\log(2+1/(\alpha_0r))$ and a local linkage bound of order $(\alpha_0r)^{-6}$. The largest global bound still occurs at $r=1$ and has order $\alpha^{-6}$. We use the parameters of the direct construction throughout.

**Remark 3.1 (sharpness of the one-block rectangle bounds).** Let $q\ge5$ be an odd prime, and replace each vertex of $C_q$ by an independent fiber of $s\ge2$ vertices, joining consecutive fibers completely. Consider an automorphism-invariant coarse partition of positive internal degree. Any block meets two fibers. A permutation within either fiber fixes a vertex of the block in the other fiber, so it preserves the block. The block is therefore a union of entire fibers. The resulting partition of the fibers is invariant under the prime-order cyclic rotation. A nontrivial block contains at least two fibers, so it contains them all. A proposed split of this coarse block into two fine cells is also impossible. The odd-order rotation fixes both cells setwise, and every within-fiber permutation fixes a vertex outside its fiber, so it cannot interchange the cells. These automorphisms generate a transitive group.

The cover is consequently a blowup of $C_{2q}$ with one ordinary block and side size $m=qs$. Choose $T$ to be $q-1$ consecutive cover fibers. It contains equally many row and column fibers, and only its two end boundaries cross the cut. In the rectangle identity this gives $|X|+|Y|=m$ and $e(X,Y)=s^2$, with $X$ in the middle window. Hence $\beta\le1/q^2=\alpha^2/4$, where $\alpha=2/q$. For the gain bound, take $X$ on one sheet to be $(q-1)/2$ consecutive base fibers. Its neighborhood uses exactly two more fibers than $X$, since it is the union of the two adjacent shifts. With $Y$ the complement of that neighborhood, $e(X,Y)=0$ and $|X|+|Y|=(1-2/q)m$. A positive rectangle density thus requires $g<2/q$. These examples give the claimed orders of both parameters at $r=1$.

## 4. From a core to a sample and back

Two changes of vertex set occur when we assign a component to a block. We first restrict the core to a pool of free vertices or intact matched pairs. After sampling that pool, we put back vertices already assigned to the component, including its terminals. The estimates below show how much of the rectangle bound survives each operation.

### 4.1. Restriction to the free pool

Deleting faulty core edges costs at most $j_c m$ incidences in a rectangle and at most $j_c$ neighbors at any vertex. If the population consists of intact matched pairs, the projections of the original perfect matching onto its two sides are bijections. We use one projection for the rows and the other for the columns. Omitting diagonal entries to obtain a loopless digraph costs at most one additional incidence per row. Restricting to intact pairs now amounts to applying two injections from *one* index set, even though their images lie on different physical sides.

Suppose the restricted side has size $m'\ge(1-g/4)m$. A row set in the new middle window with parameter $2\tau$ lies in the old window, and
$$
 (1-g/2)m'\ \ge\ (1-g)m .
$$
Thus when $j_c/m+1/m\le\beta/2$, every new test rectangle retains at least $(\beta/2)m'^2$ incidences, in both orientations. This gives $R(g/2,\beta/2,2\tau)$. Each lower degree is at least $\gamma m-j_c-(m-m')-1$, while upper degrees can only decrease. For a prescribed vertex outside the pool, its degree into the appropriate projected side obeys the same estimate. The last unit is needed only when a diagonal is omitted.

### 4.2. Restoring the assigned vertices

Let a balanced sample have side size $s$, and add at most $\zeta s$ assigned vertices on each side, assuming that the sides, after the adjustment of Section 7.6 in the paired case, have common size $s'\le(1+\zeta)s$. Intersect a new test rectangle with the original sample. The row size falls by at most $\zeta s$, and the sum of the two sizes falls by at most $2\zeta s$. For $\zeta\le g/8$, the new middle window $2\tau$ and the new gain $g/2$ therefore give a valid test in the old sample. Its edges alone supply $\beta s^2\ge(\beta/2)s'^2$, since $\zeta\le 1/8$.

Sampled vertices keep their neighbors in the sample. A prescribed vertex has degree comparable to $\gamma s$ there by the degree estimate in Section 5. Adding the assigned vertices raises every upper degree by at most $\zeta s$. In a paired block, we first shift certain same-side endpoints to the opposite side as described in Section 7. This removes only assigned endpoints and preserves the whole sample. In an ordinary block, the two index sets already represent the same vertices.

### 4.3. Parameter changes in one block

Normalize each bound by the *current* side size. Write $(g_0,\beta_0,\tau_0,\gamma_0,a_+)$ for the core parameters of Section 3. The first two coordinates are lower bounds on the gain and edge density of a rectangle, $\tau_0$ is the cutoff for its middle window, and $\gamma_0,a_+$ are the lower and upper degree fractions. The following choices suffice in both orientations. An upper degree fraction larger than one can always be capped at one.

| Stage | Gain and rectangle density | Window cutoff | Lower and upper degree fractions |
|---|---|---|---|
| Core of side $m$ | $g_0,\ \beta_0$ | $\tau_0$ | $\gamma_0,\ a_+$ |
| Free pool of side $m'$ | $g_0/2,\ \beta_0/2$ | $2\tau_0$ | $\gamma_0/2,\ 2a_+$ |
| Sample of side $s$ | $g_0/4,\ \beta_0/128$ | $4\tau_0$ | $\gamma_0/4,\ 3a_+$ |
| After restoring assigned vertices | $g_0/8,\ \beta_0/256$ | $8\tau_0$ | $\gamma_0/8,\ 4a_+$ |
| One identification or induced restriction, from $(g,\beta,\tau,\gamma,a)$ | $g/2,\ \beta/2$ | $2\tau$ | $\gamma/2,\ \min(1,2a)$ |

For the free pool, Section 4.1 applies when the lost fraction $(m-m')/m$ is at most $g_0/4$ and $(j_c+1)/m\le\beta_0/2$. These losses also imply $j_c+(m-m')+1\le\gamma_0m/2$ with the slack between $\tau_0$ and $\gamma_0$ chosen below. Since $m'\ge m/2$, the upper degree is at most $2a_+m'$. Sample vertices and future assigned vertices satisfy the degree estimate of Section 5.2 with a lower mean $\gamma_0/2$ and upper mean $2a_+$. They therefore have degree at least $\gamma_0s/4$ and at most $(2a_++\gamma_0/2)s\le3a_+s$. Lemma 5.1 gives the other three sample parameters.

For the next row, let $\zeta s$ bound the number of vertices added on either side and require $\zeta\le g_0/32$, one eighth of the sample gain. The intersection argument of Section 4.2 gives the stated rectangle bound. Each retained sample vertex and each added vertex has at least $\gamma_0s/4$ neighbors in the sample. The final side has order at most $(1+\zeta)s$, while adding vertices increases any degree by at most $\zeta s\le a_+s$. The degree bounds in the table follow. If a paired layer has unequal sides, the endpoint changes in Section 7.6 remove only assigned vertices before this row is applied. Section 8.1 verifies the free-pool and addition budgets.

The last row is the estimate of Section 6.1. Its side order $u$ falls to $u'\ge(1-g/4)u$, and diagonal omission costs at most $u'$ incidences. It applies also to the residual graph after the ladder vertices are removed. Choose the initial window so that $\gamma_0/\tau_0\ge2^{18}$. The ratio on entry to Lemma 6.1 is then at least $2^{18}/64=4096$. Each use of the last row divides that ratio by at most four. The bipartite matching identification and the two successive identifications for prescribed endpoints use at most three such steps in sequence, leaving a ratio of at least $64$. The restriction for short-path avoidance or for the residual factor inside the Hamilton cycle construction costs at most one further step along either branch, leaving at least $16$. Each of these finitely many operations changes the side-order threshold and the pair capacity only by absolute factors. Indeed the expression $\gamma^{-2}g^{-3}(a/\beta+\log(2/(\gamma\beta g)))$ changes by at most an absolute factor when its five arguments change by the factors displayed in one row, and $u'\ge u/2$ in a restriction. At the sample stage the corresponding order requirement is supplied directly by Section 5.4.

## 5. Exact-size simultaneous sampling

A component may need a different number of vertices from each block. We first show that one sample of a given size inherits the rectangle and degree bounds, even when it must contain a prescribed vertex. We then use this conditional estimate to partition an entire pool into good samples of unequal sizes. The conditional estimate controls dependence between groups that compete for the same vertex.

### 5.1. Inheritance of rectangle bounds

Let $D\colon V\times V\to[0,1]$, where $|V|=m$, and write $D(X,Y)=\sum_{x\in X,\,y\in Y}D(x,y)$. For this section, $\operatorname{RECT}(g,\beta,\tau)$ denotes the one-sided inequality
$$
D(X,Y)\ge\beta m^2
\quad\text{whenever}\quad
\tau m\le |X|\le(1-\tau)m,\qquad |X|+|Y|\ge(1-g)m.
$$

**Lemma 5.1 (sampling a rectangle bound).** Assume that $D$ satisfies $\operatorname{RECT}(g,\beta,\tau)$, where $0<\beta\le g\le\tau<1/4$ and $\beta,g\le1/8$. Put $h=\min\{g^2,\beta\}$. There are absolute constants $C,c>0$ such that, whenever
$$
m\ge s\ge C\,\frac{\log(2/(\beta g))}{\beta h},
$$
the restriction of $D$ to a uniform $s$-element subset $W$ satisfies $\operatorname{RECT}(g/2,\beta/64,2\tau)$ with probability at least $1-\exp(-chs)$. The same estimate holds conditional on $W$ containing any specified vertex. If $D$ and $D^{\mathsf T}$ both satisfy the hypothesis, both conclusions hold on the same sample, after adjusting $C$ and $c$. One may identify the row and column sets by any fixed bijection.

*Proof.* Fix an order on $V$ to break ties. We first encode each potential obstruction $(X,Y)$, with $\varnothing\ne X,Y\subseteq W$, using a short tuple and two positions in the sample. For $y\in V$, let $p_y$ be the average of $D(x,y)$ over $x\in X$. Take $k_{\mathrm{w}}=\lceil256/\beta\rceil$ independent uniform draws from $X$, and let $f_y$ be the corresponding average. Since $D(x,y)\in[0,1]$, we have $\operatorname{Var}(f_y)\le p_y/k_{\mathrm{w}}$. If $p_y>0$, both $(f_y-2p_y)_+$ and $(p_y-2f_y)_+$ are at most $(f_y-p_y)^2/p_y$. Both vanish if $p_y=0$. We may therefore fix a tuple for which
$$
\sum_{y\in W}\bigl[(f_y-2p_y)_++(p_y-2f_y)_+\bigr]\le 2s/k_{\mathrm{w}}.
$$
Let $Y'$ consist of the $|Y|$ elements of $W$ with smallest $f_y$. Using $\sum_{y\in Y'} f_y\le \sum_{y\in Y} f_y$ and the two error bounds gives
$$
\frac{D(X,Y')}{s^2}\le \frac{4D(X,Y)}{s^2}+\frac{4}{k_{\mathrm{w}}}.
$$
Order the whole population by $f_y$. Let $B$ be the initial segment ending at the last element of $Y'$, so $W\cap B=Y'$. Next put $w_B(x)=D(\{x\},B)/m$ and order $V$ by $w_B(x)$. Let $A$ be the initial segment ending at the $|X|$th sample element in this order. Among all $|X|$-element subsets of $W$, the set $A\cap W$ minimizes the sum of $w_B(x)$. The tuple and the two boundary elements determine $A$ and $B$ in the whole population.

We compare the sizes of these two initial segments in the sample and in the population and estimate the mass of their rectangle. Put $\delta=\beta/64$. Except on an event of probability at most $\exp(-chs)$, all these estimates hold simultaneously for every encoding above:
$$
 \begin{aligned}
 \left|\frac{|A\cap W|}{s}-\frac{|A|}{m}\right|,
 \ \left|\frac{|B\cap W|}{s}-\frac{|B|}{m}\right|&\le g/8,\\
 w_B(x)&\le 2D(\{x\},B\cap W)/s+\delta \quad (x\in W),\\
 D(A,B)/m^2&\le (2/s)\sum_{x\in A\cap W}w_B(x)+\delta.
 \end{aligned}
$$
The same bounds hold conditional on one prescribed vertex belonging to the sample. Appendix B proves them by conditioning on the tuple and the two boundary positions before applying concentration without replacement.

Suppose now that $(X,Y)$ violates the asserted rectangle bound in $W$. Both sets are nonempty because $g\le\tau$. Since $|A\cap W|=|X|$ and $|B\cap W|=|Y|$, the two size estimates give
$$
\tau\le |A|/m\le1-\tau,\qquad (|A|+|B|)/m\ge1-3g/4.
$$
The minimizing property of $A\cap W$ and the mass estimates give
$$
\begin{aligned}
D(A,B)/m^2
&\le \frac2s\sum_{x\in X}w_B(x)+\delta\\
&\le 4D(X,Y')/s^2+3\delta\\
&\le 16D(X,Y)/s^2+16/k_{\mathrm{w}}+3\delta\\
&< (1/4+1/16+3/64)\beta<\beta.
\end{aligned}
$$
This contradicts $\operatorname{RECT}(g,\beta,\tau)$. The argument used the same sample on both sides and allowed arbitrary overlap of $X$ and $Y$. A union bound for $D$ and $D^{\mathsf T}$ proves the final assertion. $\square$

### 5.2. Degrees of sample vertices and prescribed endpoints

Suppose the in- and out-neighbor indicators on the free population have means in $[a,Ka]$ for each eligible sample vertex and each prescribed outside endpoint assigned to the group, where $K\ge1$ is fixed. Conditioning on one prescribed element and on the identity of a sampled vertex fixes at most two positions. The preceding additive estimate with error $a/2$ puts each sampled degree in $[as/2,(K+1)as]$ with failure probability at most $2\exp(-c_3a^2s)$ for $s\ge C/a$. For a population of matched pairs, apply the same estimate to the indicator on the appropriate side. Both projections of the pairs are bijections.

Assume there are at most $K_0s$ prescribed outside endpoints. A union bound over them, the sample vertices and both directions gives simultaneous degree and rectangle estimates with failure probability at most
$$
\exp\bigl(-c_4\min\{g^2,\beta,a^2\}s\bigr).
$$
For the core parameters, $K,K_0$ are fixed and $g=O(a)$, so the rectangle threshold absorbs the factor $O((1+K_0)s)$. In general it suffices to impose in addition $s\ge Ca^{-2}\log(2(1+K_0)/a)$. The allocation fixes the outside endpoints before the sample is drawn. Thus the failure event for a group depends only on its unordered subset.

### 5.3. Simultaneous samples of prescribed sizes

Let $s_1,\ldots,s_k$ sum to $m$. For each $i$, let $B_i$ be a bad event for a uniform $s_i$-element subset. Assume that its probability, both unconditionally and conditional on containing any specified value, is at most $\exp(-\kappa s_i)$, where $0<\kappa\le1$. If
$$
s_i\ge (2/\kappa)\log(8/\kappa)\qquad (1\le i\le k),
$$
there is a partition of the population into groups of the prescribed sizes in which every group avoids its bad event.

To prove this, take a uniform bijection from the $m$ group positions to the population. Each bad ordered assignment on all positions of a single group defines a canonical event $E$. Distinct assignments on the same group are disjoint. The conflict graph of partial injections is a negative-dependency graph [8, Theorem 1]. Join all events sharing a position or a value. The enlarged graph retains negative dependency, since every set of nonneighbors in it is a set of nonneighbors in the original graph.

For $E$ on group $i$, put $x_E=\exp(\kappa s_i/2)\Pr(E)$ and $U=\exp(-\kappa\min_i s_i/2)$. The total weight incident to one position is at most $U$. For a population value $v$, the corresponding sum is at most
$$
\sum_i \exp(\kappa s_i/2)\Pr(B_i\mid v\in W_i)\frac{s_i}{m}\le U,
$$
where $W_i$ is the sample on group $i$ and $\Pr(v\in W_i)=s_i/m$. Thus $x_E\le U\le1/2$, and the total weight of the neighbors of $E$ is at most $2s_iU$. Their product of $1-x$ is at least $\exp(-4s_iU)$. Since $4U\le\kappa/2$, we have $\Pr(E)\le x_E\prod_{E'\sim E}(1-x_{E'})$. The asymmetric local lemma [8, Lemma 3] gives positive probability of avoiding every bad assignment. The estimate holds for any number of groups. Apply it independently in distinct free populations.

### 5.4. Sample sizes for the cores

For $g\asymp\alpha\sqrt r$, $\beta\asymp\alpha^2r^{3/2}$, $a\asymp\alpha r$ and $g^2\le\beta$, all the sample-size requirements above follow from
$$
s\ge S=C\alpha^{-4}r^{-5/2}\log(4/\alpha).
$$
Indeed one may take $\kappa\ge c g^2$, and the rectangle threshold dominates $\kappa^{-1}\log(8/\kappa)$. For $0<\alpha\le1/2$ and $r\ge1$, one has $S\le C'\alpha^{-6}/r$. Hence a free sample of size at least $\ell_i/(16r)$ suffices whenever $\ell_i\ge C''\alpha^{-6}$.

## 6. Local spanning linkage from two-sided rectangles

Throughout this section $\beta$ denotes the rectangle density and $a$ the upper degree fraction of the current graph. Let $R(g,\beta,\tau)$ denote $\operatorname{RECT}(g,\beta,\tau)$ for a square incidence matrix of side $m$ and for its transpose. In a digraph, the rows represent tails and the columns represent heads. We allow at most one arc in each direction between two distinct vertices.

**Lemma 6.1 (local spanning linkage).** Suppose that
$$
0<\beta\le g\le \tau\le\gamma/4096,\qquad \gamma\le a\le1,\qquad
\Lambda=\gamma^{-2}g^{-3}\left(\frac{a}{\beta}+\log\frac2{\gamma \beta g}\right).
$$
There are absolute constants $C,c>0$ for which the following statements hold when $m\ge C\Lambda$.

1. A loopless digraph on $m$ vertices satisfying $R(g,\beta,\tau)$, with minimum in- and outdegree at least $\gamma m$ and maximum outdegree at most $am$, has a Hamilton cycle. For any $1\le p\le cg^2m$ ordered pairs $(a_i,b_i)$ with all $2p$ vertices distinct, there are vertex-disjoint directed $a_i$–$b_i$ paths whose union spans the digraph. For symmetric adjacency this gives undirected paths.
2. Let $G$ be bipartite with two parts of size $m$. Suppose its incidence matrix satisfies $R(g,\beta,\tau)$ and every degree belongs to $[\gamma m,am]$. For $1\le p\le c\min\{g^2,\beta\}m$, every choice of $p$ disjoint opposite-part pairs is joined by vertex-disjoint paths covering both parts.

*Proof.* We first route short paths while avoiding previously used vertices. Those paths will form small structures, called ladders, that can absorb the cycles of a factor. After constructing the Hamilton cycle we force the prescribed endpoints by identifying each arrival with the next departure.

### 6.1. Short paths avoiding a prescribed set

Let the row and column maps from a new set of order $m'$ into the original set be injections, with $m'\ge(1-g/4)m$. The resulting relation, after omitting its diagonal, satisfies $R(g/2,\beta/2,2\tau)$ if $\beta m\ge2$. Indeed, the new middle window is contained in the old one, $(1-g/2)m'\ge(1-g)m$, and diagonal omission removes at most $m'$ entries from any rectangle. The lower degree bound is at least $\gamma m-(m-m')-1\ge\gamma m'/2$ and the upper outdegree bound is at most $am\le2am'$. For an induced subgraph of a loopless digraph, the diagonal was already empty.

For a row set $X$, let $R^+(X)$ consist of the vertices receiving at least $\beta m/2$ arcs from $X$. If $\tau m\le|X|\le(1-\tau)m$, then
$$
|R^+(X)|>|X|+gm.
$$
Otherwise the columns outside $R^+(X)$, together with $X$, meet the size condition and receive fewer than $\beta m^2$ arcs. If $|X|>(1-\tau)m$, every vertex has at least $(\gamma-\tau)m\ge \beta m/2$ in-neighbors in $X$. The transpose gives the corresponding claims for $R^-(X)$.

Delete any forbidden set of at most $gm/8$ vertices disjoint from the chosen ends $u,v$. Apply the restriction estimate once. Start the first layer at the surviving out-neighborhood of $u$. For a directed path, take successive robust out-neighborhoods. For an alternating path that starts with a forward arc, take successively the robust in-, out-, in-neighborhoods and so on. In the restricted graph, the first layer exceeds the lower end of the middle window. Each middle layer gains at least $gm'/2$ vertices. A layer beyond the window is followed by the entire vertex set, and full layers remain full. We may end at $v$ after at most $12/g$ steps. For an alternating path we may choose a length at least five and congruent to $1$ modulo $4$. Recover the path backward, excluding $u$ and all vertices already used. Each robust step offers at least $\beta m/8>12/g+2$ predecessors when $m\ge C_1/(\beta g)$. The first layer supplies the last required adjacency to $u$.

### 6.2. A cycle factor with no short cycles

We next construct a spanning directed cycle factor with long cycles. Hall’s theorem first gives a factor with no control over the cycle lengths. To remove a shortest cycle, we open it into a path and vary the free end by changing one incoming arc at a time. The rectangle estimate supplies enough possible ends to close a longer cycle without creating a cycle as short as the one we opened.

For Hall’s theorem, the rows are tails and the columns are heads. A small nonempty row set has enough neighbors by the minimum outdegree. A middle set has enough by the growth inequality, and a set beyond the middle window reaches every column by the minimum indegree.

The cutoff for short cycles is $k_0=\lfloor \beta m/16\rfloor$. For $1\le \ell<k_0$, suppose there is a factor of minimum cycle length at least $\ell$. Among such factors pick one with the fewest cycles of length $\ell$. If this number is positive, let $x$ belong to one of its $\ell$-cycles and remove the arc entering $x$. The result consists of a path $P_0$ beginning at $x$ and a collection of cycles. This is a prefactor in the terminology of Lo and Patel [7, Section 5].

From a prefactor with path terminus $v$, an arc $vw$, $w\ne x$, gives another prefactor. Add $vw$, remove the old arc entering $w$, and take the old predecessor of $w$ as the new terminus. In each extension forbid new termini in the first and last $k_0$ vertices of the current open path. Let $S_j$ be the termini reachable in at most $j$ extensions and let $\pi_0$ be the successor permutation of the original factor. Put $Y=(V\setminus\pi_0(S_{j+1}))\setminus\{x\}$. For $v\in S_j$ fix a prefactor witnessing reachability. Let $\pi_F^{-1}(w)$ denote the predecessor of a head $w\ne x$ in the chosen prefactor. Each extension changes the incoming arc of exactly one such head. Thus at most $j$ heads have $\pi_F^{-1}(w)\ne\pi_0^{-1}(w)$. Among the remaining heads, at most $2k_0$ have a forbidden predecessor, since $\pi_0$ is a permutation and the forbidden set has size at most $2k_0$. Every arc $vw$ with $w\in Y$ falls into one of these two classes. Indeed, every other such extension would reach $\pi_0^{-1}(w)\in S_{j+1}$, contrary to $w\in Y$. Thus
$$
e(S_j,Y)\le |S_j|(2k_0+j).
$$
If $S_j$ lies in the middle window and $|S_{j+1}|\le |S_j|+gm-1$, then $|Y|\ge m-|S_{j+1}|-1$ gives $|S_j|+|Y|\ge(1-g)m$. The rectangle bound gives $e(S_j,Y)\ge \beta m^2$, contradicting the displayed upper bound when $2k_0+j<\beta m$. Hence $|S_{j+1}|>|S_j|+gm-1$ throughout the middle window. Initially the terminus has at least $\gamma m$ out-neighbors. Excluding $x$ and the heads of the forbidden predecessors leaves at least $\gamma m-2k_0-1\ge \tau m$ distinct possible new termini. For $m\ge C_1/(\beta g)$ with a sufficiently large absolute $C_1$, we have $gm-1\ge gm/2$ and $2k_0+\lceil4/g\rceil+4<\beta m$. The reachable set consequently exceeds $(1-\tau)m$ within that many extensions. Its intersection with $N^-(x)$ then has more than $(\gamma-\tau)m>\ell$ vertices. At least one lies outside the original $\ell$ vertices of $P_0$ and can close the path.

The witness for the selected terminus has at least one extension. At the first extension every vertex of $P_0$ is forbidden as a new terminus, so the new arc enters another cycle and appends it to $P_0$. Thereafter an arc entering a separate cycle appends that cycle to the current path. If the arc enters the current path, cutting before its head removes a suffix and turns that suffix into a cycle. Its predecessor is outside the last $k_0$ vertices, so the removed suffix contains at least $k_0$ vertices. The predecessor is also outside the first $k_0$ vertices, so the whole original prefix $P_0$, of order $\ell<k_0$, survives the cut. Thus each permitted extension preserves $P_0$ and creates no cycle of length below $k_0$. The final terminus lies outside $P_0$, so closing the open path at $x$ gives a cycle of order strictly larger than $\ell$. Every other final cycle of length at most $\ell$ is inherited from the initial factor and avoids $x$. The vertex sets of the final $\ell$-cycles therefore form a proper subset of the original collection, since the opened cycle contained $x$. This contradicts the choice of factor. Induction on $\ell$ yields a factor with minimum cycle length at least $k_0$. The same argument applies after the constant losses in parameters from a restriction.

### 6.3. Ladders and absorption

We now choose the ends of the ladders used to absorb this factor. Set
$$
\nu=\lceil128a/\beta\rceil,\qquad
P=\left\lceil64\gamma^{-2}\bigl(\nu+3\log(m+1)\bigr)\right\rceil.
$$
We need $P$ ordered pairs $(u,v)$, with all $2P$ ends distinct, such that for every $(x,y)$ at least $\nu$ pairs have the arcs $ux$ and $yv$. Choose each ordered pair uniformly from the distinct unused vertices. If $2P\le\gamma m/4$ and $\gamma m\ge8$, the conditional probability of compatibility with fixed $(x,y)$ exceeds $\gamma^2/8$. This follows by counting the unused vertices in $N^-(x)$ and $N^+(y)$ and excluding equal choices. If $c(x,y)$ is the number of compatible pairs already selected, the conditional expectation of $2^{-c(x,y)}$ falls by a factor at most $1-\gamma^2/16$ at each step. Consequently, the expected sum of $2^{-c(x,y)}$ over the $m^2$ choices of $(x,y)$ is less than $2^{-\nu}$. Some selection therefore has the required property.

For each selected $(u,v)$, choose a simple alternating path of length $4q+1$ from $u$ to $v$, written in order as
$$
x_0,x_1,\ldots,x_{2q},x_{2q}^*,\ldots,x_1^*,x_0^*,
\qquad x_0=u,\quad x_0^*=v.
$$
For every odd $i<2q$ choose a directed path $Q_i$ from $x_i$ to $x_i^*$. Each path avoids all other reserved vertices and all previously used vertices except its own ends. In particular, the interior of $Q_i$ avoids the whole alternating path. For even $0\le i<2q$, the ordinary rung from $x_i$ to $x_i^*$ traverses $Q_{i+1}$. The final rung is the arc $x_{2q}x_{2q}^*$. These disjoint rungs partition all vertices of this ladder.

Arrange all rungs of all ladders in any cyclic order. Join the final vertex of each rung to the initial vertex of the next by a short directed path avoiding the other ladder vertices and earlier connector interiors. This produces a simple directed cycle $C_0$. Each ladder uses $O(1/g)$ short paths of order $O(1/g)$, including the connecting paths. The construction therefore uses at most $KP/g^2$ vertices, counting reserved ends, for an absolute constant $K$. Choose the constant $C$ in the lemma so that $KP/g^2\le gm/8$. Indeed, at $m_0=C\Lambda$ one has $\log(m_0+2)=O(\log C+\log(2/(\gamma \beta g)))$, and $(\nu+3\log(m+1))/m$ decreases for $m\ge m_0$. The same choice ensures $2P\le\gamma m/4$, $\gamma m\ge8$ and $m\ge C_1/(\beta g)$, as used above.

Delete $V(C_0)$. The remaining order $m'$ is at least $m/2$, and the restriction satisfies $R(g/2,\beta/2,2\tau)$. The residual factor constructed above has all cycle lengths at least
$$
k'=\lfloor \beta m'/32\rfloor\ge \beta m/128.
$$
Match its cycles to distinct ladders by Hall's theorem. A collection of $j$ cycles supplies at least $jk'$ arcs with distinct heads and distinct tails. For each such arc $y\to x$, at least $\nu$ ladders have their ends $(u,v)$ compatible with $(x,y)$. A fixed ladder has at most $am$ compatible arcs in this collection. Their heads are distinct out-neighbors of $u$ in the original digraph, where the maximum outdegree is at most $am$. Thus the collection has at least $jk'\nu/(am)\ge j$ neighboring ladders.

For each residual cycle we remove an arc $y\to x$ witnessing compatibility with its assigned ladder. This opens the cycle into a directed path from $x$ to $y$. On $C_0$, each ordinary rung occupies a contiguous directed subpath, which we call its interval. The rungs of one ladder may be separated by rungs of other ladders around $C_0$.

We apply the ladder switch of Lo and Patel [7, Lemma 4.4], whose single-ladder form was previously formalized by the author [23]. In the first interval of the assigned ladder we take the arc $ux$, traverse the opened cycle to $y$, and take $yv$. For every even $i\ge2$ we replace the ordinary rung from $x_i$ to $x_i^*$ by the rung through $Q_{i-1}$. Thus every interval keeps its two endpoints and every odd-indexed path $Q_i$ appears once among the new rungs. The paths joining consecutive intervals on $C_0$ remain in their original order. The ladders are disjoint, Hall's matching assigns the residual cycles to distinct ladders, and those cycles avoid $C_0$. Switching all assigned ladders therefore gives a single directed cycle that visits every old and every residual vertex exactly once. The use of a cycle factor in an absorption argument also appears in [7, Theorem 6.1].

This Hamilton cycle construction needs only $16\tau\le\gamma$ at its input. The short paths avoiding used vertices and the long-cycle factor on the complement of $C_0$ each require one restriction of the input. After either restriction the degree parameter is at least $\gamma/2$ and the window parameter is at most $2\tau$, so the former is at least four times the latter. This suffices both for the growth from the first path layer and for the initial and closing steps of the prefactor argument.

### 6.4. Recovering the prescribed pairs

It remains to prescribe the endpoint pairs. Name them $(a_1,b_1),\ldots,(a_p,b_p)$ and read indices cyclically. Identify $b_i$ and $a_{i+1}$ with a mark $z_i$, using $b_i$ as its incoming representative and $a_{i+1}$ as its outgoing representative. Keep every other vertex and define adjacency by the outgoing and incoming representatives. The two representative maps are injections, so the restriction estimates apply. Join $z_1,\ldots,z_p$ in order by short directed paths, avoiding the other marks and the interiors already used. For $p=1$ the path consists of the single mark. The total number of used or reserved vertices is $O(p/g)$, within the forbidden-set allowance when $p\le cg^2m$.

Contract this path once more, using its first vertex for incoming arcs and its last for outgoing arcs. Find a Hamilton cycle, expand the path, and split the marks. The interval after $z_{i-1}$ and up to $z_i$ lifts to a directed path from $a_i$ to $b_i$. If the marks are consecutive, the interval lifts to one arc. The resulting paths cover every unmarked vertex exactly once. Each of the two identifications costs at most a factor two in each of $g,\beta,\gamma$ and increases each of $\tau,a$ by at most a factor two. Each identification thus reduces the ratio $\gamma/\tau$ by at most a factor of four. Even after a third such loss for the matched indices in the bipartite case below, the initial ratio $4096$ leaves a ratio of at least $64$, above the $16$ used for Hamiltonicity. Decreasing $c$ and increasing $C$ by absolute factors gives the required forbidden-set and order bounds after the restrictions.

For the bipartite conclusion, orient each requested pair from its end in $A$ to its end in $B$. To choose a perfect matching, temporarily delete edges between two terminals. This reduces each degree by at most $p$ and removes at most $p^2$ edges from any rectangle. For $p\le c\min\{g^2,\beta\}m$ the necessary degree and rectangle bounds survive up to constant factors, so Hall's argument gives a perfect matching. Write its edges as $A_iB_i$. Return to the original graph and give the matched indices an arc $i\to j$ for $i\ne j$ whenever $B_iA_j$ is an edge. The two projections amount to independent permutations of rows and columns followed by diagonal omission, so the local estimates apply. The matching put each terminal in a different matched pair. A directed sequence $i_1,\ldots,i_h$ between prescribed indices now lifts to
$$
A_{i_1},B_{i_1},A_{i_2},B_{i_2},\ldots,A_{i_h},B_{i_h}.
$$
The directed linkage on the indices gives the prescribed endpoints and covers every vertex of both parts. $\square$

For later use, suppose a surviving bipartite layer has sides $A,B$ of slightly different sizes. Write $p_+,p_-$ for the numbers of prescribed pairs with both ends in $A,B$, respectively, and $p$ for the total number of pairs. Assume the balance condition $p_+-p_-=|A|-|B|$. For each same-part pair $(x,y)$ choose a distinct neighbor $w$ of $y$ in the opposite part, avoiding every terminal and every previous choice. At most $3p$ vertices are forbidden, within the available degree margin. Temporarily remove $y$ and replace $(x,y)$ by $(x,w)$. After all such replacements the two sides have equal size and all pairs have opposite-part ends. Every new $w$ was already in the layer. When the removed endpoints are prescribed outside the sample, the original sample remains intact. Apply the balanced linkage after the degree and rectangle losses for the removed vertices, and append $wy$ at each modified end. This recovers the required paths through the entire original layer.

## 7. Routing across the invariant partition

Fix the partition obtained by projecting the double cover. In an ordinary block all induced edges are core edges. In a paired block the core edges join its two fine cells. Every other edge of $G$ is a connector. Throughout the proof the same partition measures the faults $F,J$, determines which edges are connectors, and supplies the local graphs in which paths are constructed. In particular it stays fixed when roots are temporarily deleted in the proof of Theorem 2.2.

We call the vertices allotted to the $i$-th requested component its *layer*. To construct the layers we first choose their connectors and determine how many vertices of each block each layer must contain. We then allocate the actual vertices and join the connector ends inside their blocks.

### 7.1. Connector counts in paired blocks

Give the two fine cells of each of the $r$ blocks signs $+1,-1$, initially chosen independently from block to block. There are $Q=2r$ fine cells. A connector type is an available unordered pair of fine cells in different blocks, or an available same-cell edge inside one block. Define a matrix $A$ with one row per block and one column per type. Each endpoint contributes the sign of its cell to the row of its block, so a same-cell edge has one entry $+2$ or $-2$. Cell transitivity implies that all fine cells have the same number of distinct neighboring fine cells in other blocks and the same availability of a same-cell type. At each block, the two cell counts, with a same-cell type counted twice, cancel. Thus $A\mathbf{1}=0$.

The coarse support is connected because $G$ is connected. Choose a spanning tree of that support and one type on each tree edge. By reversing the two signs in selected blocks, we obtain a diagonal sign matrix $D$ for which every tree column of $DA$ has opposite entries at its ends. These tree columns span the integer zero-sum lattice. Indeed, root the tree and assign to each edge the signed sum of the demands below it, with the sign chosen for its orientation. This is the unique solution on the tree, and each coefficient has absolute value at most half the $\ell^1$-norm of the demand. The one-block tree gives the same assertion for the zero-dimensional lattice.

If every column of $DA$ has total zero, the gauged signs give a proper two-coloring of all of $G$. Conversely, if $G$ is bipartite, its two-coloring agrees with the local coloring on every connected crossing core up to a blockwise reversal. Requiring opposite signs along the tree fixes these reversals up to one common sign, so every connector then has opposite signs. In the nonbipartite case at least one column has total $+2$ or $-2$. Given a demand vector $\mathbf{u}$ in gauged coordinates whose coordinate sum is even, use this column to cancel the total, then solve the zero-sum remainder on the tree. If $\|\mathbf{u}\|_1\le B_{\rm dem}$, the first coefficient has magnitude at most $B_{\rm dem}/2$. The remaining demand has norm at most $2B_{\rm dem}$, so each tree coefficient has absolute value at most $B_{\rm dem}$. In the bipartite case the same bound holds for any demand of total zero. For integral $B_{\rm dem}$, adding $(B_{\rm dem}+1)\mathbf{1}$ leaves the demand unchanged and makes every coefficient an integer between $1$ and $2B_{\rm dem}+1$.

### 7.2. Distributing the signed imbalance among layers

In block $b$, let $\delta_b$ be the number of surviving positive vertices minus the number of surviving negative vertices. For layer $i$, let $\xi_i$ be the vector of the signs of its original path endpoints, added in the coordinates of their blocks. Set $\xi_i=0$ for a cycle. Then $\|\delta\|_1\le f$ and $\|\xi_i\|_1\le2$. We seek an integer vector $h_i$ of local side imbalances and a positive vector $z_i$ of connector multiplicities such that
$$
 \sum_i h_i=\delta,\qquad
 \|h_i\|_1\equiv\ell_i\pmod2,\qquad
 A z_i=2h_i-\xi_i.
$$
The factor two has a direct meaning. For a path that alternates between the two cells of a block, the sum of the two endpoint signs equals twice the difference between its two side sizes. We shall apply this identity to the local paths in each paired block.

Fix a root block $o$ and write $e_b$ for its coordinate vectors. Suppose first that $G$ is bipartite. In gauged coordinates start layer $i$ at $h'_i=(\mathbf{1}^{\mathsf T}D\xi_i/2)e_o$. This is integral. Its norm has the prescribed parity by the parity condition for the path or cycle. The aggregate endpoint condition makes $D\delta-\sum_i h'_i$ a zero-sum vector. Distribute signed copies of $e_b-e_o$ for $b\ne o$ to realize this difference. At most $f$ copies are needed, since the coordinates away from $o$ are those of $D\delta$. Each addition preserves both the gauged total of its layer and the parity of its norm. Returning to the original coordinates gives the desired $h_i$, and $D(2h_i-\xi_i)$ has total zero for each $i$.

If $G$ is nonbipartite, start every even layer at zero and start successive odd layers alternately at $e_o,-e_o$. Their sum is $\omega e_o$ for $\omega\in\{0,1\}$. The host order is $n=2rm$, so $\sum_b\delta_b\equiv n-f\equiv \omega\pmod2$. Write $\delta-\omega e_o$ as the sum of $\delta_b$ signed copies of $e_b-e_o$ for $b\ne o$, followed by $(\sum_b\delta_b-\omega)/2$ signed copies of $2e_o$. Here a negative coefficient reverses the sign of every copy. Their number is at most $\sum_{b\ne o}|\delta_b|+\tfrac12|\sum_b\delta_b-\omega|\le f+(f+1)/2\le2f+1$. Every copy preserves norm parity. The demand $D(2h_i-\xi_i)$ has even coordinate sum because $\xi_i$ has zero or two endpoint contributions.

In either case distribute at most $\lfloor\eta\ell_i\rfloor$ copies to layer $i$. The parameter estimates below give $\sum_i\lfloor\eta\ell_i\rfloor\ge2f+1$. The initial vectors have norm at most one, and every copy has norm two. Therefore
$$
 \|h_i\|_1\le1+2\eta\ell_i,\qquad
 \sum_i\|h_i\|_1\le t+4f+2.
$$
Apply the integer construction above with $B_{\rm dem}=2\|h_i\|_1+2$. Every type in layer $i$ has multiplicity between $1$ and $4\|h_i\|_1+5$. In each block the signed sum of all original and connector endpoints is $\xi_i+Az_i=2h_i$, coordinatewise. In particular the number of endpoints there is even, because a sum of signs has the same parity as the number of its summands.

### 7.3. Ordinary blocks and the choice of actual connector edges

For ordinary blocks take $Q=r$. In each layer double every edge of the coarse support. For a path layer also add the tree path between the two blocks of its prescribed endpoints. This path is empty if the endpoint blocks coincide. Each block then has an even number of terminals, counting original endpoints. In either block type, if there is just one block and a cycle layer has no connector type, choose one surviving core edge as its closing edge. Every layer now visits every block and has an even, positive number of terminals in each one.

A block receives at most $C r(1+\|h_i\|_1)$ endpoints in layer $i$ and at most $C r(t+f+1)$ over all layers. Indeed, a fine cell has at most $Q$ available labels for its other endpoint, and a same-cell type contributes two endpoints. These bounds include original terminals and the extra closing edge. Put $h_i=0$ in the ordinary case.

To select actual edges of the prescribed types, we use the following orbit count. An available ordered cell type has an edge avoiding a set $W$ whenever $2Q^2|W|<n$. To see this, let $G_{\rm orb}$ be the union of the translates of its type graph under a vertex-transitive group preserving the cells up to permutation. This union is regular of some degree $d_{\rm orb}>0$, and there are at most $Q^2$ ordered label translates. If $W$ covered the initial type, every translate would have a cover of size $|W|$ and thus at most $d_{\rm orb}|W|$ edges. Summing over the translates would give $nd_{\rm orb}/2=|E(G_{\rm orb})|\le Q^2d_{\rm orb}|W|$. This also proves the assertion for a same-cell edge.

Consider a connector whose endpoints must lie in cells $U,V$, allowing $U=V$. Let $W$ be the intersection of $U\cup V$ with the union of the faulty vertices, the original terminals, the previously selected connector endpoints, and both endpoints of every faulty connector. An edge of the prescribed type avoiding $W$ survives and has two unused endpoints. In the paired case each type is used at most $K=9t+16f+8$ times over all layers, by summing $4\|h_i\|_1+5$ and using $\sum_i\|h_i\|_1\le t+4f+2$. A fine cell has at most $Q-2$ types leading to other blocks and at most one same-cell type, which contributes two incidences. In the ordinary case each type is used at most $3t$ times, since a layer uses two copies of a coarse edge and at most one further copy along its tree path. In both cases at most $2QK$ selected endpoints can lie in $U\cup V$. Thus
$$
 |W|\le f+2t+2j_q+2QK,\qquad 2Q^2|W|\le72Q^3(t+f+j_q).
$$
Here $t\ge1$ and $Q\ge1$. Since $Q\le4/\alpha$, $t\le n/L$ and $f+j_q\le c\alpha^3n$, the last quantity is at most $4608(\alpha^3/C+c)n$. The choices in Section 8.1 make this strictly smaller than $n$, as required for the orbit count.

When there is just one block and no connector type, reserve a core edge for each cycle layer. At any step the original terminals and both ends of earlier closing edges occupy at most $2t$ vertices in all. A vertex outside this set and $F$ has at least $d_*-j_c-f-2t>0$ available core neighbors, where $d_*\ge\alpha n/2$ is the core degree. This supplies the closing edges successively with disjoint endpoints, also avoiding every original terminal.

### 7.4. Local orders with the prescribed row and column sums

In the ordinary case, apportion the row total $\ell_i$ among the columns of sizes $|C_b\setminus F|$, where $C_b$ is block $b$. Round the proportional allocation within one, preserving both sets of margins. For any nonnegative matrix with integer row and column sums this rounding follows by taking the floors and sending the remaining integer margins through a bipartite network. Give each fractional entry an edge of capacity one. The fractional parts form a feasible flow. Integrality gives the required rounding. Each ordinary column has size at least $n/r-f\ge n/(2r)$ under Section 8.1. Its rounded allotment in row $i$ is therefore at least $\ell_i/(2r)-1$, before subtracting its fixed terminals.

In a paired block write $f_{A,b},f_{B,b}$ for the numbers of faulty vertices on its positive and negative sides. For a signed integer $u$ write $u^+=\max(u,0)$, $u^-=\max(-u,0)$, and put $H_b^\pm=\sum_i h_{i,b}^\pm$. Since $\sum_i h_{i,b}=\delta_b=f_{B,b}-f_{A,b}$, the two expressions for
$$
 c_b=m-f_{A,b}-H_b^+=m-f_{B,b}-H_b^-,
 \qquad a_i=\frac{\ell_i-\|h_i\|_1}{2}
$$
give one common column margin and an integer row margin. The aggregate estimates give $c_b\ge m/2$, and the layer estimates give $a_i\ge\ell_i/4$. Their totals agree because the sum of the component orders is $n-f$, and the total number of signed excess vertices is $\sum_i\|h_i\|_1$. Round the matrix $a_i c_b/\sum_j a_j$ as above, obtaining integers $x_{i,b}$. Since $\sum_i a_i\le n/2$ and $m=n/(2r)$,
$$
 x_{i,b}\ge\frac{\ell_i}{8r}-1.
$$
Allot $x_{i,b}+h_{i,b}^+$ vertices of side $A$ and $x_{i,b}+h_{i,b}^-$ vertices of side $B$ to layer $i$ in that block. Their difference is exactly the imbalance required by its terminals.

### 7.5. Protecting terminals and distributing the matching partners of faults

We need a matching on the *full* paired core, including faulty vertices, to identify their surviving partners. Let $S$ consist of the faults and all fixed terminals in that core. For this matching alone, delete faulty core edges and all edges with both endpoints in $S$. The latter restriction removes at most $|S_A||S_B|$ edges from any rectangle and costs at most $|S|$ in maximum degree. The retained minimum degree is at least $\gamma m-j_c-|S|$, and a tested rectangle retains at least $\beta m^2-j_cm-|S_A||S_B|$ edges. Here $|S|/m=O(r^2(\varepsilon+1/L+1/n))$ by Section 7.3. With the slack in Section 8.1 these estimates leave minimum degree at least $\tau m$ on both sides and positive edge count in each middle rectangle of total side size at least $m$. These facts imply Hall's condition. A nonempty $X$ of size less than $\tau m$ has enough neighbors from the degree of one vertex. If $|X|>(1-\tau)m$, every opposite vertex has a neighbor in $X$. In the middle range the inequality $|N(X)|<|X|$ would produce the empty rectangle $X\times(B\setminus N(X))$. Once the matching is chosen, the extra edge prohibition is lifted for local routing.

Each matched edge incident with a terminal has its other endpoint outside $S$. Its two vertices therefore survive and are assigned together to the unique layer of that terminal. Every pair meeting a fault leaves one surviving vertex. Suppress the block subscript temporarily and write $u_A=f_B$, $u_B=f_A$ for the numbers of such vertices on the respective sides. The number of additional free pairs to split in block $b$ is
$$
 q_b=\max(0,H^+-u_A)=\max(0,H^--u_B).
$$
The equality follows from $H^+-H^-=u_A-u_B$. Before this split, at least $m-f_A-f_B-\sum_iT_{i,b}$ pairs are free, where $T_{i,b}$ counts the terminal-incident pairs in layer $i$. Section 7.3 bounds the subtracted term by $O(r(t+f+1))$, while $q_b\le H^+\le t+4f+2$. The resulting total divided by $m=n/(2r)$ is $O(r^2(\varepsilon+1/L+1/n))<1$ with our constants. Thus $q_b$ distinct free pairs are available to split. The two pools now contain $u_A+q_b$ and $u_B+q_b$ available single vertices. They can be apportioned independently among layers according to the quotas $h_{i,b}^+$ and $h_{i,b}^-$. On either side the number left over is
$$
 R_b=u_A+q_b-H^+=u_B+q_b-H^-\le\min\{f_A,f_B\}.
$$
If $q_b>0$ this remainder is zero. If $q_b=0$ it is bounded by both $u_A$ and $u_B$. A bijection between the leftover vertices on opposite sides gives balanced pairs for counting purposes. Their two vertices may be nonadjacent. Rounding the proportional allocations gives nonnegative integers $R_{i,b}$ with sum $R_b$ and error strictly below one from $R_b\ell_i/(n-f)$. In particular $R_b=0$ gives $R_{i,b}=0$ in every layer.

The remaining quota for free intact matched pairs is
$$
 s_{i,b}=x_{i,b}-T_{i,b}-R_{i,b}.
$$
Its sum over $i$ is exactly $m-f_A-f_B-\sum_iT_{i,b}-q_b$, the number of free intact pairs left in the block. In fact $T_{i,b}=O(r(1+\eta\ell_i))$ by the endpoint count and $R_{i,b}\le f\ell_i/(n-f)+1$ by rounding. Dividing their sum by $\ell_i/r$ gives $O(r^2(1/L+\eta+\varepsilon))$. The single-vertex quotas have already been accounted for in the row margin $a_i$. Consequently $s_{i,b}\ge\ell_i/(16r)$ after decreasing the budgets and increasing $L$. For an ordinary block subtract its fixed terminals directly from the rounded vertex allocations to obtain the same lower bound. Apply simultaneous sampling to the free vertex pools or the free pools of intact matched pairs, with all previously assigned vertices included in the appropriate lists of external anchors. This gives each layer its exact quota and the required rectangular and degree estimates, including the degrees of its anchors.

### 7.6. Joining the pieces into a single component

Fix a layer. Its selected physical edges match their own terminals. If the layer represents a path, join its two prescribed ends by a virtual edge. This gives a perfect matching of all terminals in the layer. Within each block their number is even, so we can choose a second perfect matching by pairing terminals in the same block. The union of the two matchings consists of alternating circuits. A pair used in both matchings forms a circuit of length two with two copies of the pair.

Suppose more than one circuit remains. Some block contains terminals from two different circuits. To see this, first recall that every block has a terminal in this layer (Section 7.3). If each block met only one circuit, label the block by that circuit. Every edge of the coarse support is represented by a physical connector in this layer. For ordinary blocks Section 7.3 doubled each support edge. For paired blocks Sections 7.1–7.2 assigned positive multiplicity to every available type. The two blocks at the ends of a support edge would therefore carry the label of the same circuit, the one containing that connector. Since the coarse support is connected, all block labels would agree, leaving only one circuit. The same conclusion holds when there is just one block, since all terminals lie there.

In a shared block, remove one local pair from each of two circuits that meet there. This opens each circuit into a path. Join the paths at both ends with two crossed pairs inside that block. The new circuit contains exactly the terminals of the original two. Each switch reduces the number of circuits by one and leaves every physical edge and the virtual edge, when present, fixed. Repetition yields a single alternating circuit.

In an ordinary block apply the local spanning linkage to the local pairs. For a paired block, write $p_+,p_-$ for the numbers of $++$ and $--$ pairs. The signed endpoint identity gives $p_+-p_-=h_{i,b}$, exactly the difference of the side sizes assigned to this layer. For each same-side pair $x,y$, choose a fresh core neighbor $z$ of $y$ on the opposite side, avoiding all fixed terminals and previous choices. The degree bound at each anchor, together with the local bound on terminal counts, permits this greedy choice in the good sample. Reserve $yz$, remove $y$ temporarily, and use $x,z$ as the local pair. Each removed vertex was a fixed anchor, so the good sample is intact. The two sides have lost $p_+$ and $p_-$ assigned endpoints, respectively. Since their original difference was $p_+-p_-$, they now have equal size, and every request joins opposite sides. Apply the stability estimate for adding anchors and the bipartite local linkage, then restore $y$ by appending the reserved edge.

Replace each local pair in the circuit by its local path. For a path layer remove the virtual edge, leaving the two prescribed ends. Within each block the local paths are vertex-disjoint and cover precisely its allotment to the layer. They use only surviving core edges, including the edges reserved at same-side ends. Every connector of an actual type lies outside the core edge set $E_0$. It joins different blocks or stays in one fine cell of a paired block, so it cannot occur on a local path.

There is one additional case in Section 7.3. A cycle layer in a single block with no connector type uses an auxiliary *core* edge as its closing edge. Its two ends are the only terminals of that layer. The local path between them has order $\ell_i\ge3$, so its ends are nonconsecutive on the path and the closing edge is unused. Thus in every case the layer gives one simple component of order $\ell_i$. The allotments over the layers partition the surviving vertices.

Section 8 verifies the sample sizes, local pair counts, and fault budgets required in this construction.

## 8. The density bounds and the odd-cycle obstruction

### 8.1. Choosing the two global constants

*Proof of Theorem 2.1.* Sections 3 through 7 supply the partition, its local linkages and their joins. It remains to choose $C$ and $c$ in an order that makes all three constructions possible. In this calculation $\alpha$ denotes the capped actual density $\min(d/n,1/2)$. For a smaller declared density the hypotheses require longer components and allow fewer faults, so the same construction applies. Let $r$ denote the number of projected blocks, with $1\le r\le2/\alpha$. A bounded number of restrictions and matching reindexings changes the absolute constants in the following estimates.

| Quantity to be controlled | Sufficient scale or upper bound |
|---|---|
| Side size needed for sampling and degree inheritance | $C_0\alpha^{-4}r^{-5/2}\log(4/\alpha)$ |
| Side size needed to link the prescribed pairs | $C_0\alpha^{-6}r^{-4}$ |
| Allowed local pairs, as a fraction of the final side | $c_0 g^2\asymp\alpha^2 r$ |
| Fraction removed from one fine cell | $C_0r^2(\varepsilon+1/L+1/n)$ |
| Assigned vertices, as a fraction of one free sample | $C_0r^2(\eta+\varepsilon+1/L)$ |
| Fraction of the orbit bound spent avoiding used vertices | $C_0r^3(\varepsilon+1/L+1/n)$ |

The first two rows explain the exponent. For sampling we have $\min(g^2,\beta)=g^2$. For linkage the local size bound is a constant times
$$
 \gamma^{-2}g^{-3}
 \left(\frac{a_+}{\beta}+\log\frac{2}{\gamma\beta g}\right).
$$
Here $a_+/\beta\asymp\alpha^{-1}r^{-1/2}\ge c_1\alpha^{-1/2}$, so the first term in parentheses dominates the logarithm up to an absolute factor. Using $\gamma\asymp\alpha r$ and $g\asymp\alpha\sqrt r$ gives $\gamma^{-2}g^{-3}(a_+/\beta)\asymp\alpha^{-6}r^{-4}$. In particular the local linkage estimate already requires the sixth power in this argument at $r=1$. Its proof budgets both the construction of the ladders and the subsequent absorption of the residual cycles. Proposition 2.3 below gives a separate necessary bound from a family of examples.

The table in Section 4.3 gives an explicit sufficient choice, $\tau_0/\gamma_0\le2^{-18}$, for the window of the initial core. It leaves $4096\tau\le\gamma$ at the entry to Lemma 6.1 and sufficient margin through each later restriction. Now set $\eta=c_1'\alpha^3$ and $\varepsilon=c_2'\alpha^3$, choosing $c_1'$ sufficiently small and then $c_2'$ sufficiently small in relation to $c_1'$. Since
$$
 \frac{r^2\alpha^3}{g^2}=O(\alpha r),\qquad
 \frac{r^2\alpha^3}{\beta}=O(\alpha\sqrt r),\qquad
 r^3\alpha^3=O(1),
$$
and $r\varepsilon=O(c_2'\beta)$, these choices pay for the forbidden matching edges, the removal of vertices from free pools, the shifted terminals, and the selected local pairs. Thus we first fix the core window, then $c_1'$, then $c=c_2'$. Finally we increase $C$ until $1/L\le\eta/2$ and the lower bound $\ell_i/(16r)$ meets both side-size requirements in the table. Since $n\ge L$, the same choice controls the terms in $1/n$.

It remains to check that the allocations fit. Increasing $C$ in $L=\lceil C\alpha^{-6}\rceil$ makes $1/L$ and $1/n$ small enough relative to $\alpha^3$. The number of requests satisfies $t\le(n-f)/L$, so the total number of available slots is at least
$$
 \sum_i\lfloor\eta\ell_i\rfloor
 \ \ge\ \eta(n-f)-t
 \ \ge\ \tfrac12\eta(n-f)
 \ \ge\ 2f+1 .
$$
Each free side contains at least $\ell_i/(16r)$ vertices or intact pairs. This is enough for the linkage bound because $r\ge1$, and for the sampling bound because $\alpha^2\log(4/\alpha)$ is bounded on $(0,1/2]$. We can enlarge $C$ once more to cover integer rounding in both estimates. The paths and cycles constructed in Section 7 therefore exist with the uniform constants asserted in Theorem 2.1. $\square$

### 8.2. The odd-cycle lower bound

*Proof of Proposition 2.3.* Figure 2 gives the example on ten vertices. For the general construction, let $q$ be the largest odd integer at most $2/\alpha$. Then $q\ge5$ and $q>2/\alpha-2$. Replace each vertex of $C_q$ by a set of $s\ge2$ independent vertices and join consecutive sets by all $s^2$ possible edges. This graph is connected, nonbipartite, and vertex-transitive. Its order is $qs$ and its degree is $2s$, so $d/n=2/q\ge\alpha$ however large we take $s$.

Choose distinct endpoints $x,y$ in the same fiber. Request a path of order $q-1$ from $x$ to $y$ and a cycle on all remaining vertices. The projection to $C_q$ would send the path to a closed walk of odd length $q-2$. Give each step of that walk its sign $+1$ or $-1$ around the cycle. Closure makes the sum divisible by $q$, yet the sum is odd and has absolute value at most $q-2$. This is impossible. Taking $s$ arbitrarily large rules out every universal integer threshold $L\le q-1$. Thus $L\ge q>2/\alpha-2$. $\square$

![The obstruction for $q=5$ and $s=2$. The projection sends the distinct prescribed endpoints $x$ and $y$ to vertex $0$. A path of order four between them would project to a closed walk of length three on the pentagon.](figures/fig-odd-cycle.png)

**Observation 8.1 (isolating a vertex).** In any finite simple graph, a vertex $x$ of degree $d_x$ becomes isolated if its $d_x$ neighbors are deleted. It also becomes isolated if all vertices survive and its $d_x$ incident edges are deleted. For the second construction, consider any partition of the edges into core edges and connectors. If $k$ edges of the deleted star lie in the core, the maximum degree of those edges is exactly $k$, including when $k=0$. The other $d_x-k$ edges are faulty connectors. Thus $j_c+j_q=d_x$ for every such partition.

To see the implication for the density parameter, fix $0<\alpha\le2/5$ and take the odd-cycle blowup of Proposition 2.3. Each vertex has $d=2s$ neighbors on $n=qs$ vertices. In both constructions the isolated vertex prevents a cycle through all survivors. The host is nonbipartite, and taking $s$ large makes the one-cycle request compatible with any prescribed minimum order, even after deleting the neighbors. For either choice of faults the normalized cost is
$$
 \frac{d}{n}=\frac{2}{q},\qquad \alpha\le\frac{2}{q}<\frac{\alpha}{1-\alpha},
$$
since $2/\alpha-2<q\le2/\alpha$. This family gives an upper bound of order $\alpha$ on a universal allowance. Theorem 2.1 guarantees $c\alpha^3$. The optimal order between them remains open.


## 9. Subdivisions, marked cycles, and Hamiltonicity

### 9.1. Subdivisions with prescribed roots and lengths

*Proof of Theorem 2.2.* Choose the absolute constants in Theorem 2.1 from the outset so that $\varepsilon\le\alpha/8$ and $L\ge\max(3,\lceil16/\alpha\rceil)$ for every $0<\alpha\le1/2$. These inequalities follow by bounding $c$ above and $C$ below by absolute constants in their definitions. Let $\varphi$ and the lengths $\lambda_e\ge L+1$ be as in the statement. Summing $\lambda_e-1$ gives $n-f-|V(H)|$, so $|E(H)|\le n/L$.

Reserve a distinct surviving neighbor $x_{v,e}$ of $\varphi(v)$ for each incidence $v\in e$, together with the corresponding surviving edge. Exclude the faulty vertices, all roots, and all previously reserved neighbors. At each choice at least
$$
 \alpha n-f-|V(H)|-j_c-j_q-2|E(H)|>0
$$
neighbors are eligible, by the fault bound and $L\ge8/\alpha$. Apply Theorem 2.1 with $F'=F\cup\varphi(V(H))$ and the same faulty edges $J$. For each $e=uv$, request a path of order $\lambda_e-1$ from $x_{u,e}$ to $x_{v,e}$. These endpoints are distinct, the orders are at least $L$, and their sum is $n-|F'|$.

In a bipartite host write $\sigma_v=\sigma(\varphi(v))$. The sign of $x_{v,e}$ is $-\sigma_v$, so the path-order condition for $e=uv$ is precisely that $\lambda_e$ is even if and only if $\sigma_u=\sigma_v$. Its aggregate endpoint condition over all edges becomes
$$
 -\sum_{v\in V(H)}\deg_H(v)\sigma_v
   =2\left(\Delta_F-\sum_{v\in V(H)}\sigma_v\right).
$$
This is the assumed signed-degree identity. Both conditions are necessary by alternation and by summing the signed degrees in a subdivision.

Restore both reserved incidence edges of every path. The replacement of $e$ now has $(\lambda_e-2)+2=\lambda_e$ edges. The interiors avoid all roots, are mutually disjoint, and together cover all surviving nonroot vertices. Isolated roots return as isolated vertices of the spanning subgraph. This proves the assertion. $\square$

If $H$ has no isolated vertices, its roots may instead be paid for from half the budget. Choose the same constants so that $L\ge4/\varepsilon$. This holds uniformly by increasing $C$ after fixing $c$. Then $|V(H)|\le2|E(H)|\le2n/L\le\varepsilon n/2$, and $f+j_c+j_q\le\varepsilon n/2$ suffices.

### 9.2. Marked cycles

*Proof of Corollary 2.4.* Let $p$ be the number of path requests and let $k_{\mathrm{tot}}=\sum_i k_i$ count the marks over all marked cycles. Each path and each marked gap uses at least $L$ vertices in the order budget, so $(p+k_{\mathrm{tot}})L\le n-f$. We turn each marked gap into an ordinary path request by reserving its first edge.

The chosen partition has core degree at least $\alpha n/2$. The common constants give $L\ge\lceil16/\alpha\rceil$ and $f+j_c\le\varepsilon n\le\alpha n/8$. For each mark $w_j$ we choose a neighbor $b_j$ joined to it by a surviving core edge. We exclude all marks, original path endpoints, and previously chosen neighbors. The number of neighbors ruled out at any step is at most $f+j_c+2p+2k_{\mathrm{tot}}\le\alpha n/4$, so the choices can be made distinct.

Replace the gap from $w_j$ to $w_{j+1}$ by a path of order $g_j$ from $b_j$ to $w_{j+1}$. Together with the unaffected components the new orders still sum to $n-f$, and all the new endpoints are distinct. In a bipartite host $b_j$ has sign $-\sigma(w_j)$, which gives the required parity for the new path. The change in the endpoint sign sum on marked cycle $i$ is
$$
 \sum_{j=1}^{k_i}\bigl[-\sigma(w_j)+\sigma(w_{j+1})\bigr]=0 .
$$
Thus the refined request satisfies Theorem 2.1.

Restore each reserved edge $w_jb_j$ and traverse the paths in the specified order. From $w_j$ to $w_{j+1}$ we use exactly $1+(g_j-1)=g_j$ edges. The paths were disjoint, so this operation gives disjoint simple cycles with the same vertex coverage. For a single mark the reserved edge joins the two ends of a path of order at least three and is distinct from its edges. $\square$

The projection in Proposition 2.3 also gives an obstruction for markings. Two distinct marks in the same fiber of an odd-cycle blowup cannot be joined by an odd walk shorter than the base cycle, since it would project to a closed odd walk of the same length.

### 9.3. A single spanning cycle

*Proof of Corollary 2.5.* Enlarge $A$ so that $A^6\ge64C$ and set $\alpha=\min(d/n,1/2)$. The hypotheses imply $n\ge d\ge A n^{5/6}$, hence $n\ge A^6$. If $\alpha=1/2$, this gives $n\ge64C$. If $\alpha=d/n$, the degree bound gives $d^6\ge C n^5$, equivalently $n\ge C\alpha^{-6}$. Since $n$ is an integer, either case yields $n\ge L$.

Take $F=J=\varnothing$ and request one cycle of order $n$. If the host is bipartite with parts $U,V$, regularity gives $d|U|=d|V|$, so its order is even and its imbalance is zero. The request satisfies Theorem 2.1 in either case. $\square$

The exponent $5/6$ records how the minimum component order varies with density in Theorem 2.1. For a single Hamilton cycle in Cayley graphs, [27] gives a smaller sufficient degree. The general vertex-transitive extension is announced in [1].

## 10. Formal verification

Lean represents each component by a vertex sequence. It checks consecutive edges, cycle closure, disjointness and coverage of all surviving vertices. The partition precedes the choice of faults, lengths, endpoints and roots. On marked cycles, the successor permutation records the cyclic order, including cycles with just one mark.

Appendix C bounds $L\alpha^6$ and $N\alpha^6$ by one absolute constant, giving the rounded threshold in Theorem 2.1. Lean 4.35.0 checked the declarations below in the namespace `DenseVTSpanning`. Comparator matched their pinned statements and Nanoda checked the exported proofs.

| Lean declaration | Result checked |
|---|---|
| `e12d_proof` | Theorem 2.1. Prescribed component orders and endpoints. |
| `e17_proof` | Theorem 2.2. Spanning subdivisions with prescribed roots and lengths. |
| `e18Upper_proof` | Theorems 2.1 and 2.2. Uniform thresholds and one block partition. |
| `e18Lower_proof` | Proposition 2.3. The minimum-order obstruction. |
| `x06_anchored` | Corollary 2.4. Marked and ordinary components together. |
| `anchorPhysical_exact_gaps` | Corollary 2.4. Edge counts between successive marks. |
| `x06_short_odd_gaps_impossible` | Section 9.2. Short odd gaps in the same fiber are impossible. |
| `one_spanning_cycle_of_routes` | Corollary 2.5. From a cycle request to Hamiltonicity. |
| `slA13_hamiltonian_five_sixths` | Corollary 2.5. The degree condition yields Hamiltonicity above an absolute host order. |
| `review_hamiltonian_all_orders` | Corollary 2.5. An absolute coefficient works at every positive order. |
| `review_global_fault_budget` | Corollary 2.6. Counting each faulty edge once suffices. |
| `review_uniform` | Corollaries 2.7 and 2.8. Shared partition and constants for all requests. |
| `review_isolated_survivor_obstruction` | Observation 8.1. An isolated survivor rules out a spanning cycle. |
| `review_neighborhood_cycle_obstruction` | Observation 8.1. Deletion of a full neighborhood. |
| `review_linear_fault_obstruction` | Observation 8.1. The vertex-fault fraction on arbitrarily large blowups. |

The formal companion [26] gives the source files and reproducible checks, including separate Lean proofs for the matching cut after Corollary 2.6 and the edge-deletion example in Observation 8.1. The single-ladder switch used in Section 6.3 comes from the author's earlier collection [23]. The author also gave a formal proof of the Hamilton-cycle existence part of the fixed-density theorem of Christofides, Hladký and Máthé [24]. The quantitative estimates and their assembly into exact spanning partitions are proved in the present development.

## 11. Open problems

Two quantitative questions remain even for the partition theorem without marked vertices. The first concerns the minimum component order. In the absence of faults, Proposition 2.3 requires a universal order threshold greater than $2/\alpha-2$, whereas Theorem 2.1 permits $L=\lceil C\alpha^{-6}\rceil$. Can the linkage estimate be strengthened enough to reduce the upper exponent? In the one-block case, sampling alone already works at order $O(\alpha^{-4}\log(4/\alpha))$.

The second question concerns faults when the minimum component order may depend on $\alpha$. What is the largest normalized allowance for which every compatible request still has a spanning realization? The sufficient cubic allowance and the linear obstruction in Observation 8.1 leave room for improvement. Determining the order even when all faults are vertices, or all faults are edges, would narrow this gap.

For edge faults counted individually there is a constraint on possible examples. Mader proved that the edge connectivity of a connected vertex-transitive graph of positive degree $d$ equals $d$ [25, Theorem 6, p. 28]. Thus, when all vertices survive, disconnecting the host requires at least $d\ge\alpha n$ faulty edges. A counterexample with fewer than $d$ edge faults would have to obstruct the prescribed spanning partition in a connected surviving graph. For the budget of Theorem 2.1, the core edges in $J$ contribute only their maximum degree. Since $j_c+j_q$ can be smaller than $|J|$, Mader's theorem alone gives no corresponding lower bound for that cost.

## Appendix A. A direct invariant cut estimate

For a vertex-transitive graph on $M$ vertices with degree at least $a_0M$, the following construction gives $R$ invariant blocks of common internal degree $d_R$. They retain all but $a_0M/8$ of the original degree, and their cut coefficient is at least $a_0M/(4096\sqrt R)$. Section 3 applies this assertion to the double cover.

*Proof.* Let $\Gamma$ act transitively on a $d$-regular graph of order $M$, and let $S$ have density $\rho=|S|/M\in(0,1/2]$. For uniform $g\in\Gamma$ set
$$
 p(x,y)=\Pr\!\left[\mathbf{1}_S(gx)\ne\mathbf{1}_S(gy)\right].
$$
This is an invariant pseudometric. Transitivity and a double count give, for every $x$,
$$
 \sum_{y\sim x}p(x,y)=\frac{2e(S,S^{\mathrm c})}{M},
 \qquad
 \Pr[gx,gy\in S]=\rho-\frac12p(x,y).
$$
The sum of the latter probabilities over all $y$ is $\rho|S|$. On $B_x=\{y:p(x,y)\le \rho/2\}$ each probability is at least $3\rho/4$, so $|B_x|\le4|S|/3\le2M/3$.

Put $a=d/M$. Keep the edges $xy$ with $p(x,y)<\min\{a,\rho\}/64$. The lost degree at any vertex is at most
$$
 \frac{128\,e(S,S^{\mathrm c})}{\min\{d,|S|\}}.
$$
Suppose this quantity is at most $d/2$. If the retained graph were connected, it would contain a geodesic from $x$ to a vertex outside $B_x$. Set $K=\lceil12\rho/a\rceil$. Every vertex within retained distance $K+1$ of $x$ belongs to $B_x$, by the triangle inequality and $(K+1)\min\{a,\rho\}/64\le14\rho/64$. The geodesic therefore extends past distance $K+1$. Its closed neighborhoods at positions $0,3,\ldots,3\lfloor K/3\rfloor$ are disjoint, lie in $B_x$, and together contain at least $(K/3)(d/2)\ge2\rho M$ vertices. This contradicts $|B_x|\le4\rho M/3$. Thus the components of the retained graph give a proper invariant partition. The graphs induced on these components are isomorphic and vertex-transitive, and each retains at least the degree just estimated.

Iterate this construction starting from a graph of degree at least $a_0M$. At a stage with $R$ equal blocks of common internal degree $d_R$, set $h_R=a_0M/(4096\sqrt R)$. If a block has a cut with smaller side $S$ and boundary less than $h_R\min\{d_R,|S|\}$, refine that block by the construction above, using its full automorphism group. Transport the refinement to each of the other blocks. Each refinement at least doubles $R$, and its degree loss is at most $128h_R$. The total loss is less than
$$
 \frac{a_0M}{32}\sum_{j\ge0}2^{-j/2}<\frac{a_0M}{8}.
$$
In particular the loss at each stage satisfies the half-degree hypothesis used above. The procedure terminates, since the number of blocks increases and every block contains at least $d_R+1$ vertices. The final blocks are connected, and every internal cut satisfies
$$
 e_B(S,B\setminus S)\ge h_R\min\{d_R,|S|,|B\setminus S|\}.
\qquad\square
$$

## Appendix B. Concentration for the rectangle witnesses

Fix a tuple and the two boundary positions from Section 5.1. The four simultaneous comparisons there involve the sizes of the initial segments $A,B$, the row mass against $B$ for each sampled row, and the total mass on $A\times B$. We prove the estimates for the uniform sample and for a sample containing one specified element. Throughout, $k_{\mathrm{w}}=\lceil256/\beta\rceil$ and $h=\min(g^2,\beta)$.

*Proof.* Represent $W$ by an ordered sample without replacement. When conditioning on the inclusion of a given element, put it in the first position. Fix the positions of the tuple, allowing repetitions, and of the two boundary elements. For a test involving a particular sampled row, also fix its position. Condition on the values in these positions and on the forced first value, if present. There are at most $j\le k_{\mathrm{w}}+4$ distinct fixed positions. For a function $Z\colon V\to[0,1]$ fixed by this conditioning, write $p$ for its population mean, $\mu$ for its mean on the remaining population, and $b_0$ for its mean on the fixed values. Then
$$
\mathbb E[\operatorname{mean}_W Z\mid\text{fixed values}]-p
=\left(\frac js-\frac jm\right)(b_0-\mu).
$$
For $j=0$ the conditional mean equals $p$. The remaining $k=s-j$ positions are a uniform sample without replacement. Hoeffding's convex comparison and bounded-variable inequality [6, Theorem 4, (6.2) and (2.3)] imply
$$
\Pr\!\left(\left|\operatorname{mean}_W Z-p\right|>g/8
       \,\middle|\,\text{fixed values}\right)
\le 2\exp(-c_1g^2s)
$$
when $j/s\le g/16$ and $k\ge s/2$. Apply this estimate to the indicators of $A$ and $B$.

For the mass estimates, put $\delta=\beta/64$ and $t=\log 2$. If $T$ is the sum of $Z$ over the $k$ remaining positions, the same convex comparison, followed by the chord bound for $\exp(-tx)$ on $[0,1]$, gives
$$
\mathbb E[\exp(-tT)\mid\text{fixed values}]
\le \bigl(1-(1-\exp(-t))\mu\bigr)^k\le\exp(-k\mu/2).
$$
By Markov's inequality, $T/k\ge\mu/2-\delta/8$ except with probability at most $\exp(-tk\delta/8)$. On this event,
$$
p-2\operatorname{mean}_W Z\le j/m+j/s+\delta/4\le\delta
$$
when $j/s\le\delta/8$. Apply the estimate first to $Z(y)=D(x,y)\mathbf{1}_B(y)$ for each sampled $x$, and then to $Z(x)=\mathbf{1}_A(x)w_B(x)$. It gives
$$
w_B(x)\le 2D(\{x\},B\cap W)/s+\delta,\qquad
D(A,B)/m^2\le \frac2s\sum_{x\in A\cap W}w_B(x)+\delta.
$$

There are at most $4s^{k_{\mathrm{w}}+3}$ choices of positions and tests. The conditional estimates are uniform in the fixed values, so a union bound gives all four comparisons simultaneously with failure probability at most $\exp(-chs)$. Indeed, the lower bound on the sample size in Lemma 5.1, denoted here by $s_0$, makes $j/s$ small enough for both bias estimates. For sufficiently large $C$, it also gives $(k_{\mathrm{w}}+3)\log s\le c_2hs$ for any prescribed small absolute $c_2>0$. To see this, use $k_{\mathrm{w}}=O(1/\beta)$ and $\log s_0=O(\log C+\log(2/(\beta g)))$, and then the decrease of $(\log s)/s$. These bounds also apply when $s=m$. $\square$

## Appendix C. The pinned quantitative statement

The following declaration is reproduced from `SL_Challenge.lean`. The two bounds on integer thresholds imply the common rounded threshold in Section 2. The existential quantifier for the partition comes before the fault and request quantifiers inside the last two predicates.

```lean
def E18Upper : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
    ∃ L N : ℕ, 3 ≤ L ∧ (L : ℝ) * α ^ 6 ≤ C ∧ (N : ℝ) * α ^ 6 ≤ C ∧
      ∀ (n : ℕ) (G : SimpleGraph (V n)), N ≤ n → Host α G →
        ∃ P : Partition n, Admissible α G P ∧ TruncatedCuts α c G P ∧
          RoutesAt (c * α ^ 3) L G P ∧ SubdivisionsAt (c * α ^ 3) L G P
```

## Acknowledgments

The author is deeply grateful to his wife María Paz and his children Lucas, Juan Cristóbal, Francisca, Raimundo and Benjamín for their love, patience and support.

## Use of artificial intelligence and computational tools

Claude, by Anthropic, and ChatGPT/Codex, by OpenAI, were used to explore and check arguments and to prepare the manuscript.

The author remains responsible for the arguments, citations, code and presentation. No AI system is listed as an author.

## References

[1] D. Bradač, M. Bucić, M. Christoph, Z. Hunter, O. Janzer, A. Müyesser and B. Sudakov. *Hamilton cycles in vertex transitive graphs of polylogarithmic degree*. Work in preparation. Listed under Working Drafts on [M. Bucić’s research page](https://sites.google.com/view/matija-bucic/research), accessed December 3, 2026.

[2] D. Christofides, J. Hladký and A. Máthé. *Hamilton cycles in dense vertex-transitive graphs*. Journal of Combinatorial Theory, Series B 109 (2014), 34–72. <https://doi.org/10.1016/j.jctb.2014.05.001>.

[3] M. Christoph, Z. Hunter and B. Sudakov. *Thinning and sprinkling: from robust sampling to almost Hamiltonicity*. 2026. [arXiv:2609.30165](https://arxiv.org/abs/2609.30165).

[4] L. DeBiasio. *Inheritance of expansion and oriented Hamilton cycles in robust expanders: a regularity-free proof*. 2026. [arXiv:2610.09072](https://arxiv.org/abs/2610.09072).

[5] R. J. Faudree and R. J. Gould. *Precise location of vertices on Hamiltonian cycles*. Discrete Mathematics 313 (2013), 2772–2777. <https://doi.org/10.1016/j.disc.2013.08.012>.

[6] W. Hoeffding. *Probability inequalities for sums of bounded random variables*. Journal of the American Statistical Association 58 (1963), 13–30. <https://doi.org/10.1080/01621459.1963.10500830>.

[7] A. Lo and V. Patel. *Hamilton cycles in sparse robustly expanding digraphs*. Electronic Journal of Combinatorics 25 (2018), P3.44. <https://doi.org/10.37236/7418>.

[8] L. Lu and L. A. Székely. *Using Lovász local lemma in the space of random injections*. Electronic Journal of Combinatorics 14 (2007), R63. <https://doi.org/10.37236/981>.

[9] Z. Wang, S. Wei and J. Yan. *Spanning subdivisions in robustly expanding digraphs*. 2026. [arXiv:2604.27452v2](https://arxiv.org/abs/2604.27452v2).

[10] B. Bedert, N. Draganić, A. Müyesser and M. Pavez-Signé. *The Lovász conjecture holds for moderately dense Cayley graphs*. 2026. [arXiv:2603.08675v2](https://arxiv.org/abs/2603.08675v2).

[11] C. Groenland, S. Longbrake, R. Steiner, J. Turcotte and L. Yepremyan. *Longest cycles in vertex-transitive and highly connected graphs*. Bulletin of the London Mathematical Society 57 (2025), 2975–2990. <https://doi.org/10.1112/blms.70134>.

[12] M. Bucić, M. Christoph, A. Pokrovskiy and R. Steiner. *Towards the Lovász conjecture via sublinear expanders*. 2026. [arXiv:2606.09742v2](https://arxiv.org/abs/2606.09742v2).

[13] B. Li and A. Methuku. *A nearly linear bound for the Lovász conjecture*. 2026. [arXiv:2609.38135v2](https://arxiv.org/abs/2609.38135v2).

[14] J. Ma and Z. Zhao. *Linear circumference in vertex-transitive graphs*. 2026. [arXiv:2610.02053](https://arxiv.org/abs/2610.02053).

[15] N. Draganić, R. Montgomery, D. Munhá Correia, A. Pokrovskiy and B. Sudakov. *Hamiltonicity of expanders: optimal bounds and applications*. Forum of Mathematics, Pi 14 (2026), e23. <https://doi.org/10.1017/fmp.2026.10039>.

[16] A. Müyesser. *Hamiltonicity of mildly pseudorandom regular graphs*. 2026. [arXiv:2609.35766](https://arxiv.org/abs/2609.35766).

[17] D. Kühn, D. Osthus and A. Treglown. *Hamiltonian degree sequences in digraphs*. Journal of Combinatorial Theory, Series B 100 (2010), 367–380. <https://doi.org/10.1016/j.jctb.2009.11.004>.

[18] D. Kühn, A. Lo, D. Osthus and K. Staden. *The robust component structure of dense regular graphs and applications*. Proceedings of the London Mathematical Society 110 (2015), 19–56. <https://doi.org/10.1112/plms/pdu039>.

[19] V. Gruslys and S. Letzter. *Cycle partitions of regular graphs*. Combinatorics, Probability and Computing 30 (2021), 526–549. <https://doi.org/10.1017/S0963548320000553>.

[20] M. Pavez-Signé. *Spanning subdivisions in Dirac graphs*. Combinatorics, Probability and Computing 33 (2024), 121–128. [arXiv:2306.03994](https://arxiv.org/abs/2306.03994).

[21] G. N. Sárközy and S. Selkow. *Distributing vertices along a Hamiltonian cycle in Dirac graphs*. Discrete Mathematics 308 (2008), 5757–5770. [Journal article](https://www.sciencedirect.com/science/article/pii/S0012365X07008631).

[22] V. Coll, C. Magnant and P. Salehi Nowbandegani. *Degree sum and graph linkage with prescribed path lengths*. Discrete Applied Mathematics 257 (2019), 85–94. <https://doi.org/10.1016/j.dam.2018.09.008>.

[23] J. P. Traverso Gianini. *Robust expanders: spanning structures and Hamilton decompositions*. Formalization collection, 2026. [Palomar record, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-22-000032&version=1). [Source at ce7f10c](https://github.com/jtraverso/overfull-criteria/tree/ce7f10c99acd753956f214fa93f1b9f48ecba654).

[24] J. P. Traverso Gianini. *Hamilton cycles in dense vertex-transitive graphs*. Formal proof in Lean of the Hamilton-cycle existence part of [2, Theorem 2], 2026. [Source at ec4ba5d](https://github.com/jtraverso/dense-vertex-transitive-hamiltonicity/tree/ec4ba5d3c380d73889c17dfc35a397427718756b). [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-03-000045&version=1).

[25] W. Mader. *Minimale $n$-fach kantenzusammenhängende Graphen*. Mathematische Annalen 191 (1971), 21–28. <https://doi.org/10.1007/BF01433466>.

[26] J. P. Traverso Gianini. *Formal companion to Exact spanning path and cycle partitions in dense vertex-transitive graphs*. Preprint 1.0 (2026). <https://github.com/jtraverso/exact-spanning-partitions/blob/main/preprints/DENSEVT/05_formalization/companion-en.pdf>.

[27] D. Bradač, M. Bucić, M. Christoph, Z. Hunter, O. Janzer and A. Müyesser. *Hamilton cycles in Cayley graphs of polylogarithmic degree*. Lean formalization by S. Zhang (2026). <https://github.com/shengtongz/lovasz-opus>. [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-26-000003&version=1).

[28] Y. Cheng, Z. Wang and J. Yan. *A Dirac-type theorem for arbitrary Hamiltonian $H$-linked digraphs*. 2024, v3 (2025). <https://arxiv.org/abs/2401.17475v3>.

[29] R. J. Gould, C. Magnant and P. Salehi Nowbandegani. *Placing specified vertices at precise locations on a Hamiltonian cycle*. Graphs and Combinatorics 33 (2017), 369–385. <https://doi.org/10.1007/s00373-017-1762-y>.

[30] Y. Cheng, Z. Wang and J. Yan. *Spanning $H$-subdivisions and perfect $H$-subdivision tilings in dense digraphs*. 2024, v3 (2026). <https://arxiv.org/abs/2411.07786v3>.

[31] Z. Wang and S. Wei. *Spanning $H$-subdivisions with prescribed path lengths*. 2026. <https://arxiv.org/abs/2608.15786v2>.

[32] M. Bucić, M. Christoph, A. Pokrovskiy and R. Steiner. *Lovász conjecture holds asymptotically*. 2026. [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-09-30-000015&version=1).
