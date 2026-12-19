# Where one-sided Koszul recovery first develops extra points

On the adjacent boundary let \(m=4\ell+1\), \(r=5\ell+1\), \(\ell\ge2\), and \(2r\le3n\). The rank-drop test of the [two-bridge theorem](README.md) no longer generically returns just the original factors. Its one-sided incidence is generically reduced of length

\[
2\ell^2+3\ell+1
   = r+4\binom{\ell}{2}.
\]

The extra points are not extra decompositions. This result bounds what the specified one-sided membership test can certify. It does not show that rectangular reconstruction is impossible on this boundary.

## Witness with one bridge

Use the quotient model from the main theorem, but with five-label groups and **one** bridge, with nonzero coefficients on all groups. Choose the smooth conics through each group's points pairwise transverse with no triple point. Choose the original label points on their conics away from all intersections and the bridge off all conics. Then a candidate \(a\) can be on zero, one or two of the conics. The same elimination gives \(q_p=\rho_pQ_p\), supported on the conics through \(a\). The bridge gives one linear relation \(\sum_p\theta_p\rho_pQ_p(a_{\rm bridge})=0\) with all coefficients nonzero.

If \(a\) is on at most one conic, all \(\rho_p\) vanish and only an original pair survives. At an intersection of two conics, there is instead exactly one projective choice of the two nonzero \(\rho\)'s. Every corresponding quadratic can be written \(\lambda_1h_2-\lambda_2h_1\) because it vanishes at \(a\). The bridge equation gives precisely the consistency needed to solve for its label coefficients. All non-bridge labels also have at least one nonzero \(\lambda_j(a_i)\), so their coefficients are uniquely determined up to the relation gauge. The resulting line is not zero in the quotient, since a zero quotient lift only produces zero quadratics after removing the gauge. Thus it gives one spurious projective pair for each of the four intersections of each pair of conics.

Simplicity at the planted points is proved as before: their first-order quadratic multiples are killed by the bridge. At a spurious point, the two nonzero multiples in \(\rho_pQ_p(a)=0\), \(\rho_qQ_q(a)=0\) require its tangent to be simultaneously tangent to the two conics. Transverse intersection makes that projective tangent zero. Once \(a\) is fixed, the projective fiber is a reduced single point because its defining conditions are linear in \(b\). Therefore the whole witness incidence is reduced.

## Why this is the generic count

The image \(I\) has quotient dimension \(q=3m-2r=2\ell+1\). On \(\mathbb P(A)\), \(a^\perp\) forms the universal rank-two subbundle \(S=\ker(A^*\otimes\mathcal O\to\mathcal O(1))\). The linear test for \(b\) is a vector bundle map

\[
B\otimes\mathcal O\longrightarrow (S^*)^{\oplus q}.
\]

The target rank is \(2q=m+1\). Its first rank drop from \(m\) has expected codimension two; the finite witness proves it has that codimension on a nonempty open set. On the same chart there is no rank drop by two, since every witness fiber in \(b\) has vector dimension one and the rank-drop-by-two condition has a closed projective image in the parameter space. Thus the determinantal points agree locally with the incidence points. Thom–Porteous gives their degree as

\[
c_2((S^*)^{\oplus q})=q+\binom{q}{2}=\frac{q(q+1)}2
\]

in units of the square of the hyperplane class, since \(c_1(S^*)=H\) and \(c_2(S^*)=H^2\). The proper projection and the reduced witness give an open set with reduced fibers. This proves the generic count.

## Exact replay

    python3 -B one_bridge.py

The [replay](one-bridge.json) uses the \(3\times9\times8\), rank-11 case with two conics. One is \(yz=x^2\). The second restricts along \((t,t^2,1)\) to \((t-1)(t-2)(t-3)(t-4)\), so all four spurious directions are field-rational at the three checked odd primes. Scanning all projective directions recovers exactly 11 planted pairs and those four extras. This tests the explicit witness; the characteristic-zero generic length follows from the bundle proof.
