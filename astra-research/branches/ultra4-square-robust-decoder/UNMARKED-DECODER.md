# The two corrupted modes need not be known

The half-radius in [the decoder](TWO-MARGINAL-DECODER.md) is unchanged if the error is only promised to have at least two small marginal ranks and their positions are unknown. This follows from a stronger orbit-distance statement. The generic result past the half-radius still assumes the two small modes are specified.

## Hybrid slice distance

Let \(n\ge3\), over any field. For two ordinary square multiplication tensors in independently changed bases, set \(\Delta=T'-T\). If its B flattening rank is less than \(n\) **and every individual B slice has matrix rank less than \(n\)**, the tensors are equal. In fact for the rectangular tensor \(\langle a,n,n\rangle\) with the marked square \(n\times n\) mode, the same proof applies with the bounds \(<n\) on the marked marginal and \(<a\) on every marked slice.

Write \(f\) for the relative dual map on the marked mode. The slice ranks of the two tensors are multiples of the multiplicity (\(a\) in the rectangular case): their ranks are that multiplier times \(\operatorname{rank}Y\) and \(\operatorname{rank} f(Y)\). Their difference in ranks is bounded by the rank of the difference slice. Thus \(f\) preserves ordinary matrix rank. A standard sandwich or transpose-sandwich follows from the rank-one rulings, as in the earlier [orbit-distance proof](../ultra4-square-secant-lift/ORBIT-RANK-DISTANCE-EXACT.md). Absorb the two sandwich ends into the other modes.

The marked difference kernel \(W\) has codimension \(<n\), so over the algebraic closure it contains an invertible physical \(Y_0\) by the dimension bound on singular matrix subspaces. Set \(Y=Y_0 X\), and absorb the resulting fixed invertible factors into the remaining coordinate maps. The two slices now read
\[
  I_a\otimes X \quad \text{and} \quad L(I_a\otimes \sigma(X))R,
\]
where \(\sigma\) is identity or transpose and \(I_n\) lies in the new \(W\). Equality at \(I_n\) gives \(R=L^{-1}\). Therefore every \(n\times n\) block of \(L\) obeys the corresponding scalar-block intertwining condition on \(W\).

* **If \(\sigma\) is identity**, every block commutes with \(W\). An \(n\times n\) nonscalar matrix has centralizer dimension at most \(n^2-2n+2\), from the Jordan centralizer sum-of-squares formula. Since \(\dim W\ge n^2-n+1>n^2-2n+2\), every block is scalar. Then \(L\) commutes with all \(I_a\otimes X\), so the tensors agree.
* **If \(\sigma\) is transpose**, after replacing \(W\) by \(W^{\mathsf T}\), the blocks lie in the linear space of \(A\) satisfying \(AY=Y^{\mathsf T}A\) for every \(Y\in W\). This space is stable under transpose. If a member of rank at least two is nonsymmetric, its nonzero alternating part \(A-A^{\mathsf T}\) has even rank at least two and is also a member, in every characteristic. If it is symmetric, use the member itself. In either case there is a symmetric or alternating member \(H\) of rank \(s\ge2\). Choose a congruence basis splitting its radical; conjugate the \(Y\)'s correspondingly. The top \(s\)-by-\(s\) block of \(HY\) is symmetric or skew-symmetric, and the top-right \(s\)-by-\((n-s)\) block is zero. Even in characteristic two this imposes at least
\[
   s(n-s)+s(s-1)/2\ \ge\ n
\]
independent linear conditions, since the displayed concave quadratic attains its minimum over \(2\le s\le n\) at an endpoint. This contradicts \(\operatorname{codim} W<n\). The entire linear block space therefore has upper rank one. Any such space has all image vectors in a fixed line or all rows in a fixed line: otherwise the sum of two incompatible rank-one matrices has rank two. Consequently the assembled block matrix \(L\) cannot be invertible. This rules out transposition.

All reasoning over the algebraic closure descends to an equality over the original field. Both strict thresholds are individually attainable in the square case. Change just the marked mode by a coordinate transvection to get marked marginal \(1\) and maximum marked-slice rank \(n\). Change an opposing mode by a coordinate transvection to get marked marginal \(n\) and maximum marked-slice rank \(1\).

## Unknown labels

Suppose \(S=T_1+E_1=T_2+E_2\), and each \(E_i\) has some two marginal ranks at most \(r\), with possibly different marked pairs. The pairs share at least one leg, say B. The B marginal of \(T_2-T_1\) is at most \(2r\). Furthermore for every B contraction, each error slice has rank at most \(r\), because each pair includes some opposing low mode. Thus every B slice of the difference also has rank at most \(2r\). The hybrid theorem gives \(T_1=T_2\) for \(2r<n\). To recover, run the two-chart algorithm for the three possible pairs and verify the corresponding two residual caps against the original input. There is only one acceptable tensor. The same explicit transvection split in the marked decoder proves sharp worst-case ambiguity at \(\lceil n/2\rceil\).

This stronger distance is a statement about differences of changes of basis of genuine multiplication tensors, not about general tensor rank. It covers the case where the two candidates' low-rank perturbations live on different pairs of modes; adding marginal bounds directly cannot generally handle that case.

