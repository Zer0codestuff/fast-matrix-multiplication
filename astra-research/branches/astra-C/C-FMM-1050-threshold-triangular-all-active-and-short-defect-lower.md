# C1050. Threshold triangular class: every gate crosses, and a short-slice algebraic lower

Work within C1048's exact triangular tensor \(M_X=X\otimes I_t+\Delta_X\), where the cross is source \(L\) to disjoint target \(H\), both nonzero, \(l=\dim L,h=\dim H\). No exclusion of all such class, nor arbitrary higher-pole arcs.

## 1. In a rank-3t decomposition every term crosses in the opposite direction

Contract the triangular error by weighting H=1, L=0 and remaining directions strictly between 0 and 1 (ramify if needed), giving actual error order 1. For a constant b_i,c_j overlap with \(i\ne j\) that is nonzero, its valuation after *primitive normalization* is exactly \(\max_{\mathrm{supp}c_j}w-\min_{\mathrm{supp}b_i}w\). The unnormalized width overlap is unchanged by the gauge; the valuation is solely the two compensating primitive scalar factors. F826 forces ≥1. Hence every nonzero offdiagonal overlap has **both** b_i a nonzero component on L and c_j a nonzero component on H.

If a nonzero b_i lacked its L-component, it would be annihilated width-wise by every other c_j. Applying any \(M_X\) to b_i in the exact decomposition then gives a scalar multiple of b_i. But on this vector \(\Delta_X=0\) (its physical width is in the complement to L), so \(M_X b_i=(X\otimes I)b_i\), and no line is invariant under every physical X. Contradiction. Transpose the same argument for c_i lacking H. Thus **every one of the 3t exact triangular decomposition terms must have nonzero B on L and C on H**. In the contraction arc all terms attain the common primitive pole 1. In particular the opposite block (output L, input H), identically zero in the tensor, is expressed as a zero sum of all 3t nonzero short-long-long rank-one terms, not by deleting any locally inactive terms. This is an extra conditional restriction, not a proof of unreachability.

## 2. A Shitov short-slice pivot with a low-rank perturbation

Comparator: Y. Shitov, [Determining the tensor rank of (2,2,m) matrix multiplication with GPT-5.6 Sol](https://www.researchgate.net/publication/413758894_Determining_the_tensor_rank_of_2_2_m_matrix_multiplication_with_GPT-56_Sol), §§3–4. The following two-defect mechanism is adapted from that exact-rank proof, now with noncommuting square-zero cross perturbation. Let r be the actual ordinary rank and fix an actual decomposition. Suppose a chosen nonzero rank-one short slice A evaluates nonzero on every short factor of that decomposition (for a generic unconstrained rank-one A this is always so, since the rank-one variety spans all short directions). Put \(q=\operatorname{rank}M_A-t\). Then
\[
 2(r-3t+q)\ \ge\ t-2l+q,\qquad
 r\ge3t+\left\lceil(t-2l-q)/2\right\rceil .
\]
The dual statement uses h, q unchanged. In particular at r=3t one needs \(t\le2\min(l,h)+q\) for any such rank-one A. This removes opposite-extreme width ≤2 for t8, and at min width3 it removes any admissible pivot with q≤1. No generic small-q assertion is made for min width3 or 4.

Normalize A to E11 by physical GL₂. Two independent simultaneous static input/output triangular changes on the cross can subtract its trivial top-row and first-column contributions: their effect on the cross of \(M_X\) is \(P X+X Q\), since a product of two cross blocks vanishes. Thus \(M_A\) becomes ordinary E11 plus only a bottom-to-bottom \(N:L\to H\) of rank q. In particular \(U=\ker M_A\) is the physical bottom copy of \(\ker N\) (with N extended by zero), and \(U\cap(K^2\otimes L)\) has dimension \(l-q\). This normalization preserves ordinary rank and the short evaluations.

Write \(M_X=W D_X B\) with W surjective, B injective (invertible slice), and D diagonal in the term index. Let \(J=D_A B(U)\subset K:=\ker W\) with \(\dim J=t-q\). On the safe bottom subspace \(V=K^1\otimes (W_{\rm width}\setminus L)\) (choose the fixed width complement containing H), \(M_{12}v=\phi(v)\) is the corresponding pure top vector, \(M_A\phi(v)=\phi(v)\), and \(M_{21}v=0\). The two vectors
\[
 k_1(v)=D_{12}B(v)-D_A B(\phi(v)),\qquad k_2(v)=D_{21}B(v)
\]
lie in K. If their two classes vanish modulo J, write them as \(D_A B(v'),D_A B(v'')\), with \(v',v''\in U\). Multiply by D21 and D12 respectively, subtract (the diagonal matrices commute), cancel the invertible D_A, then apply W to obtain
\[
 v=M_{21}\phi(v)= M_{12}v''-M_{21}v'.
\]
Taking top component outside H gives that \(v''\) is supported on H because \(M_{21}\) kills the native bottom and all errors land in H. Thus \(\Delta_{12}v''=0\) and \(M_{12}v''\) is purely top. Taking bottom component now gives \(v=-\pi_{\text{bottom}}\Delta_{21}(v'_L)\), where \(v'_L\in\ker(N|_L)\) has available dimension at most \(l-q\). Hence the two-defect map from V into \((K/J)^2\) has kernel of dimension ≤l−q, giving \(2(r-3t+q)\ge(t-l)-(l-q)\) as claimed. This proof includes noncommuting perturbations and all characteristics, and does not upgrade the inequality from ordinary rank to border rank.

## 3. Native width deletion cross-check

Discarding the smaller extreme deletes the cross entirely and leaves a pure width \(t-k\) tensor, where \(k=\min(l,h)\). Ordinary substitution costs at least \(2k\) gates: first restrict out the corresponding opposite long input group (safe so the removed long output is then unused), then eliminate \(2k\) linearly independent coefficient vectors on the unused long side by solving pivot terms; the target on the retained widths is unaffected by any substitution of those unused coordinates. The original corresponding factors span all coordinates because of an invertible slice, and the ordinary restriction argument can also be expressed via the rank-nullity for the unused projected output forms. In this triangular rank-3t branch §1 ensures every remaining opposite long factor is nonzero after deletion of the source-side group L (and likewise transposed), so the coefficient-side \(2k\) relations are genuine. Thus \(r\ge2k+\lceil7(t-k)/2\rceil\) in the prospective rank-3t branch. For t8, k≤2 impossible; k=3 is at the equality boundary and k=4 still has slack. This matches the small-extreme range of §2 but the q-sensitive bound may additionally apply to special short pivots of wider cross blocks.
