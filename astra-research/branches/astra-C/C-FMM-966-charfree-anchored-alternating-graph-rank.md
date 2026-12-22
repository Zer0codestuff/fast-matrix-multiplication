# C966 — anchored alternating graph products, and an exact certificate for the architecture

Internal. Ordinary two-input bilinear rank, not border rank or formal quadratic rank without a prescribed partition. For a finite simple graph on \(n\) active vertices, \(e\) edges and \(c\) connected components, take one orientation per edge and \(T_{ij}=x_i y_j-x_j y_i\). Then
\[
 R(T_G)\le e+n-c
\]
with coefficients only \(0,\pm1\) and fixed order on every associative ring, including characteristic 2. This removes the invertibility of 2 in C958's forest-based construction. The bound is exact for every clique, for balanced complete bipartite, for complete bipartite with one part larger by one, and for forests; it is also tight for the vertex-local correction architecture on **any** graph, by §3. These are not dense matrix-multiplication rank/exponent records.

## 1. One product per edge, one per non-anchor vertex

Choose a vertex \(a\) per component. Compute \(S_i=x_i(y_a-y_i)\) for \(i\ne a\) in its component; take \(S_a=0\). For each oriented edge compute \(P_{ij}=(x_i-x_j)(y_i+y_j-y_a)\). Literal ordered expansion yields
\[
 T_{ij}=P_{ij}+S_i-S_j.
\]
There are \(n-c\) shared products and \(e\) private products. No division, reordered products, or invertibility assumptions. Sparse exact symbolic coefficient replay + 174,838 exact \(M_2(\mathbf Z)\) test outputs on 2,147 random general masks in fmm_C966_alt_graph_anchor.py and C-FMM-966-alt-graph-anchor.log; reversing factors gives 87,418 failures out of 87,419 comparisons.

Initial clue was a binary complete bipartite 4-vertex quotient search. fmm_C966_alt_k22_f2.cpp enumerates quotient spaces of dimension three modulo the four target slices and checks the span of their rank-one preimages. It hit after 71,633 independent triples, with a rank-seven witness; the 7 columns are explicitly printed in C-FMM-966-alt-k22-f2.log. That search is neither a lower bound nor necessary for the uniform arithmetic proof.

## 2. Matched exact cases and nontrivial limits

Quick recall of C958: a rank \(e+s\) decomposition has its gate quadratics on \(x=y\) spanning at most \(s\) scalar forms. Choose a basis subset of gate products and kill an arm of each; on the resulting linear \(U\) of dimension \(k\ge n-s\), all products vanish and hence one arm of each vanishes identically (polynomial identity, not merely finite-field point tests). The original alternating tensor has isotropic \(U\) because all gates vanish on \(U\times U\). Any physical coordinate pivots \(I\) of \(U\) are independent in \(G\); the projection of \(T(U,V)\) to all coordinates incident with a pivot is surjective, by choosing second input supported on non-pivots. Accordingly \(h=\dim T(U,V)\ge Dk\) for minimum degree \(D\). Partition gates by which arm vanishes on \(U\); the output span of each group contains \(T(U,V)=-T(V,U)\). Quotient out this common \(h\)-space to obtain \(e-h\le R-2h\), or \(s\ge h\). Consequently
\[
 R(T_G)\ge e+\left\lceil \frac{Dn}{D+1}\right\rceil
          = e+n-\left\lfloor \frac{n}{D+1}\right\rfloor.
\]
A connected graph with \(n<2(D+1)\) therefore has exact rank \(e+n-1\), including cliques, balanced complete bipartite, and complete bipartite with part sizes differing by one. Do not silently sum unequal disconnected graph ranks (no general tensor rank additivity assertion is used).

A separate exact leaf lemma: if \(i\) is a leaf with neighbor \(j\), choose any product in a decomposition having nonzero first coefficient at \(x_i\); choose \(x_i\) as a linear function of other first coordinates to annihilate this gate. Now the coefficient of \(y_i\) in the surviving output \(ij\) is still \(\pm x_j\), because the eliminated coordinate only occurred multiplied by \(y_j\). Pick a remaining gate with nonzero second coefficient at \(y_i\), and eliminate it by setting \(y_i\) linearly in other second coordinates. Project out output \(ij\); all remaining edges are unaffected. This proves \(R(T_G)\ge R(T_{G-i})+2\), with matching upper via the two plain leaf products. Induction settles all forests (including disconnected); each pendant leaf adds 2 to an arbitrary core, over all fields.

## 3. Sharp lower within the vertex-local correction model

Define this restricted model precisely: one possibly arbitrary rank-one gate for each oriented edge \(ij\), independent correction gates of the form \(x_v\ell(y)\) supported in one first-input coordinate \(v\), and output \(ij\) is its own private edge gate (times a scalar, folded into the gate) plus corrections from \(i\) or \(j\) only. One output can use any number of correction gates at its endpoints. Other edge gates or corrections at other vertices are not allowed in that output. Let \(L_v\subset V^*\) span all correction second factors at \(v\). The ordered formula of §1 is in this model after moving terms, since \(P_{ij}=T_{ij}-S_i+S_j\). Then every circuit in this model has at least \(n-c\) corrections, regardless of how blocks \(L_v\) or edge scalars are chosen.

Proof: at each edge write its private rank-at-most-one matrix as \(x_i(y_j+\ell_{ij})+x_j(-y_i+m_{ij})\), where \(\ell_{ij}\in L_i\), \(m_{ij}\in L_j\). There is a nontrivial row relation \(\alpha(y_j+\ell_{ij})+\beta(-y_i+m_{ij})=0\). Form \(d_e\in\bigoplus_v L_v\) with entries \(d_{e,i}=-\alpha\ell_{ij}\), \(d_{e,j}=-\beta m_{ij}\) and others zero. Under summing the block entries its image is \(w_e=\alpha y_j-\beta y_i\). Also \(d_{e,i}=0\) if \(\alpha=0\), and \(d_{e,j}=0\) if \(\beta=0\).

For edges of any spanning forest the vectors \(d_e\) are independent. If a dependence existed, keep its nonzero edge coefficients (forming a forest). At any retained edge \(e=ij\), cut its component across \(e\). Project the dependence to blocks on the \(i\)-side and sum entries in those blocks. Contributions of internal edges become \(w_f\), supported on coordinates from that side, and the sole boundary term is the nonzero edge coefficient times \(d_{e,i}\). Therefore \(d_{e,i}\) is supported on that side. The same holds for \(d_{e,j}\) on the other side. Since their sum is \(w_e\), we have \(d_{e,i}=-\beta y_i\), \(d_{e,j}=\alpha y_j\). These identities and the two zero-when relation rules force \(\alpha\beta\ne0\) on every retained edge. At a leaf block of the retained forest, the leaf's single nonzero edge coefficient times its single nonzero component cannot sum to zero. Contradiction. Thus \(\sum_v\dim L_v\ge n-c\), as claimed. Mixed gates not of the designated form can escape; this is an architecture lower, not a general completion of the gap in §2.

Independent finite adversarial control of the last linear algebra result: arbitrary edge row relations and arbitrary split of each \(w_e\) satisfying only the two zero rules, over F2/F3/F5/F7/F11, 900 random forest cases each; fmm_C966_alt_graph_forest_rank.py and its log. Lower proof is independent of test.

## 4. Prior-art correction

Yilin Liu, *The tensor rank of the permanent* (26 November 2026), §6 Theorem 6.1 (author PDF https://hexagonmath.org/pdf/2611.01113v1#page=5 ), already proves the all-field exact rank for the full exterior product (our clique) by the same common isotropic subspace principle, and displays the same anchored factors on the full support. It cites Fawzi et al., *Discovering faster matrix multiplication algorithms with reinforcement learning*, Nature 610 (2022), Fig. 4, https://www.nature.com/articles/s41586-022-05172-4 , for the general structured upper. The clique result and algorithm are therefore known. §1 on a mask is a direct sparse specialization with deletion of unused edge products and re-anchoring per component, not a discovery of that formula. The degree-sensitive masked lower with the two disjoint output groups, leaf increment, and restricted-architecture forest proof are the internal deltas here; no absolute priority claimed for them.
