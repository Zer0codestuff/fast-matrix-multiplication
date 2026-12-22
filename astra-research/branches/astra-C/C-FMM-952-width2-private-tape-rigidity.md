# C952 — Complete, rank-two correction crossings forced by every optimal width-two tape

**Algebraic result for separate private tapes; pending independent audit.** Let (K) be any field, and match (k) disjoint left width-two vectors to (k) right width-two vectors. The (k) desired outputs at the physical diagonal pairs ((i,i)) are the usual ordered dot products. Allow arbitrary free corrections confined to off-diagonal physical row–column pairs, and take any exact private bilinear tape of (r=k+1) products, with arbitrary field coefficients and arbitrary linear recombination. For every directed pair ((i,h)), (i
e h), the tape's unwanted tensor restricted to that one physical pair has output flattening rank **at least two**. In particular every physical crossing must be served, and a bank computed independently for that physical pair needs at least two products. This is sharp by the standard signed shared-sum tape. The completeness claim applies to width 2 and a one-dimensional excess; it is not claimed for arbitrary larger private tapes, globally mixed correction products, or unrestricted masked MM rank.

## 1. One-dimensional kernel forces binary local lanes

Write (W:K^{k+1}	o K^k) for output routing of the paid private gates. At ((i,i)) it must supply both elementary diagonal width-two coefficients along (e_i), free corrections being absent there. Thus W is onto. Select (k) pivot gates and choose lifts (alpha_iin K^{k+1}) of (e_i) supported on the pivots. Let (x) span (ker W) with (x_{j_0}=1) for the nonpivot (j_0). For the rank-at-most-one matrix (D_{ij}) of gate (j) restricted at physical pair ((i,i)), the literal coefficient equations imply
[
 D_{ij}=alpha_{ij} I_2+x_j M_i,qquad M_i=D_{i j_0}.
]
If a pivot (x_j=0), then (D_{ij}=alpha_{ij}I_2) has rank at most one for every (i), forcing every (alpha_{ij}=0). That contradicts invertibility of the pivot lift matrix. Hence all (x_j
e0).

Since (M_i) has rank at most one, the determinantal condition is
[
 0=alpha_{ij}(alpha_{ij}+x_joperatorname{tr}M_i).
]
Each (alpha_i) is nonzero, so (t_i=operatorname{tr}M_i) is nonzero. The two roots (0,-x_j t_i) are distinct also in characteristic two. After simultaneous change of left and right bases preserving the identity pairing at site (i), (M_i=t_i E_{00}): it has distinct eigenvalues (t_i,0), already over (K). Set (b_{ij}=-alpha_{ij}/(x_jt_i)in{0,1}). For every gate, both its local left and local right factors are nonzero and lie in the lane (b_{ij}): indeed (D_{ij}) is (x_jt_iE_{00}) or (-x_jt_iE_{11}). The (k) binary rows (b_i) are linearly independent over (K), by inverse pivot and nonzero row/column scaling; all have nonpivot entry zero. The statement even shows why (r=k) alone is impossible for width 2: with zero kernel, each (D_{ij}) would be a scalar identity of rank at most one.

## 2. Two ranks forced in each physical crossing

For (i
e h), gate (j) evaluated on the ordered physical pair ((i,h)) contributes a nonzero scalar times exactly the lane-pair coordinate ((b_{ij},b_{hj})). The four such evaluation vectors in (K^{k+1}), one per coordinate, have disjoint supports. The number of nonzero vectors is the number of occurring lane-pair patterns; it is at least three. In fact nonpivot supplies ((0,0)), while only one other occurring pattern would make (b_i,b_h) equal or one identically zero. Thus their span has dimension at least three before W; routing by W loses at most one. That gives the claimed rank of the residual output flattening on the pair, over any field and without assuming anything about private coefficient scaling.

Sharpness over every field is explicit. Write (U=sum_i A_{i0}), (V=sum_i B_{i0}); pay the one shared product (UV) and the (k) private products
[
 left(A_{i1}+sum_{j
e i}A_{j0}
ight)
 left(B_{i1}-sum_{j
e i}B_{j0}
ight).
]
Add (UV) to each one's output. On ordered distinct pair ((i,h)), the only nonzero output slots of the resulting crossing are the two anchored terms at outputs (i,h). They use (A_{i0}B_{h0}-A_{i1}B_{h0}) at (i) and (A_{i0}B_{h0}+A_{i0}B_{h1}) at (h). These are two rank-one ordered products and yield rank two on that pair. The identity itself works on arbitrary associative unital rings with central integer weights.

## 3. What survives for larger excess: directed cyclicity and bounded-excess transfer

For arbitrary (r=k+d), define a directed bank graph on the k matching positions: arc (i	o h) if the output vector of some coefficient at ((i,h)) is nonzero. Every vertex subset (S) of size (s) whose induced digraph is acyclic satisfies (sle d). To see this, project the private output factors modulo the target span (E_S=operatorname{span}{e_i:iin S}). They span the quotient because W is onto. Choose (k-s) gates with independent projections, so their output factors generate a complement to (E_S). Project the output along that complement, killing those gates but fixing the desired diagonal coefficients at sites S. Restrict both inputs to S. In a topological ordering of the induced digraph, the contraction by the row summing all (s) surviving output coordinates is a block triangular (2s	imes2s) matrix with (I_2) in each diagonal block. It has rank (2s) over any field. At most (r-(k-s)=s+d) surviving products imply (sle d). No assumption is made that the old off-diagonal corrections already had their output directions in (E_S). The projection preserves *zero* physical blocks regardless.

Let an undirected pair be adjacent only if **both** ordered crossings are required. If a set of (2^d) vertices has no such pair, complete all present arcs to a tournament. Any tournament of at least (2^d) vertices has a transitive subtournament of (d+1): choose one vertex, recurse on its larger in- or out-neighborhood (at least (2^{d-1})), and adjoin it. This would give an acyclic bank subset of forbidden size. Thus the undirected mutual-bank graph has independence number (<2^d). For each fixed d, the elementary estimate (R(a,b)leinom{a+b-2}{a-1}) (split by a chosen vertex and induct) guarantees a mutual-bank clique of size (Omega_d(k^{1/(2^d-1)})). Repeatedly excise such cliques until half the vertices have been covered; each remaining (k/2) positions continue to satisfy the same hereditary independence bound. As a result C951 at (epsilonge2/3) still rules out a sublinear separately pair-local bank for some masks even with an arbitrary fixed bounded private excess per polynomially large batch. The exponent in this extraction deteriorates with d; growing d and banks of mixed physical support are open in this argument.

Exact replay `fmm_C952_width2_routing_replay.py` checks the explicit normal form and diagonal/cross coefficient maps for 384 seeds on each of F₂, F₃, F₅, F₁₁, with exactly 11,904 directed crossings per field. It obtains ranks 2/3 (binary) and 2/3/4 (odd), never 0/1. This is a falsification test, not a proof of the normal form. It independently checks 17,420 signed ordered coefficients of the sharp construction over \(\mathbb Z\); the identities preserve factor order. Replay SHA 813fcc74… and log SHA 5806a362….

Prior comparison: the concrete shared-sum construction and earlier zero-bank/private-tape questions were already available in C892/C894/C944 and B's local tape work; this note establishes the exact complete-cross rigidity for an arbitrary one-excess tape and gives a different forbidden-acyclic-set statement for larger excess. No general novelty over the whole algebraic-complexity literature is asserted.
