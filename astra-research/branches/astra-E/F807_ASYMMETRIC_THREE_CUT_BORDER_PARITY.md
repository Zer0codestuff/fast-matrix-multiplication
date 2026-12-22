# F807. An all-characteristic border-parity test after two B cuts and one C cut

Private positive result for masked multiplication. It gives a possible three-term-substitution route to full width eight, but no assertion that a genuine width-eight degeneration supplies good cuts.

Let \(T=\langle2,2,t\rangle\) with the four-dimensional short leg unchanged, \(t\ge2\) even. Kill two independent vectors \(b_1,b_2\) in its B leg and a nonzero vector c in its C leg; i.e. quotient those legs by their spans. Contract the common width coordinates of \(b_i,c\) to get two physical \(2\times2\) matrices \(S_i\) (row from B, column from C). Suppose:

1. their span has dimension two and contains an invertible matrix; or
2. their span has dimension two and consists of rank≤1 matrices with a common **kernel** (a fixed row functional, varying image), in the \(S_i\) orientation just specified.

Then the geometric border rank of the masked tensor is at least \(3t-2\). At t8 this is 22, despite the ordinary single projected Koszul rank ceiling of 21. It concerns a concrete projection depending on the \(S_i\), not all arbitrary three cuts.

## 1. Off-quadric rank analysis, exact calculations

Use the usual rank-three quotient Q on short \(P^3\) and the Koszul map \(G=Q^{2t-2}\to F=(\Lambda^2 Q)^{2t-1}\), obtained from the full-width square map by deletion of six input and three output coordinates. At any center α outside the rank-one quadric D, the full map is invertible, the direct width copies of the single physical 6×6 map. Thus the masked map has full column rank iff the map
\[
  \Lambda^2Q \xrightarrow{c} (\Lambda^2Q)^{2t}
    \xrightarrow{K_{\rm full}^{-1}} Q^{2t}
    \xrightarrow{(b_1,b_2)} Q^2
\]
is injective. This is simply the intersection of the inverse image of the deleted output with the retained source.

Normalize invertible α to I using physical \(\operatorname{GL}_2\times\operatorname{GL}_2\). In Q basis \(a_{01},a_{10},a_{11}\), the omitted projected \(a_{00}\) is \(-a_{11}\). In the wedge basis (12,13,23) write an input of the single full-width map as \(x_0=(p,q,r), x_1=(s,u,v)\). Its output vectors are exactly \((u,p+v,q)\) and \((-p,-s,r-u)\). Invert these explicit equations. For a physical contracted matrix \(S=\begin{pmatrix}a&b\\c&d\end{pmatrix}\), taking its weighted contraction of the four inverse blocks gives
\[
  L(S)=\begin{pmatrix}
  -b&-d&0\\ c&0&a\\ a+d&c&b
  \end{pmatrix},\qquad \det L(S)=-(a+d)(ad-bc).
\]
On returning from α=I, physical contraction pairing makes the trace factor the nonzero linear form \(\operatorname{tr}(S\alpha)\) (with the row-column convention above). The determinant factor is nonzero iff S was invertible. This is all algebraic, no characteristic-dependent diagonalization.

Under condition 1, choose a basis of two independent invertible S from their span over the infinite geometric field. Their trace hyperplanes are independent, so off D the set where BOTH blocks fail to be individually invertible has codimension≥2. The vertically stacked map therefore has full generic column rank, with no possible off-D codimension-one rank-drop support. Under condition 2, after α=I take the stabilizer conjugation sending their common row functional to the first coordinate. A basis is E11,E21, whose two \(L\) matrices have vertically stacked rank three (explicit coordinate rows). So there is no off-D drop at all. The contrasting common-image pencil may have rank deficient everywhere, and a one-dimensional span can have a trace-hyperplane divisor; neither case is covered.

## 2. Saturated right quotient and parity

The generic column rank of the masked Koszul map is \(6t-6=2(3t-3)\); this already gives geometric border rank at least \(3t-3\). Suppose it equals \(3t-3\). In a genuine length-\((3t-3)\) rank-one arc, the dual projected map twisted by O(1) has a direct sum of all term image sheaves of rank \(2(3t-3)\), because its rank reaches this number. In the fixed target of that twisted dual, take the flat Quot of the ambient by that term image. Its specialization is a quotient of the twisted dual coker of the displayed masked matrix: the map vanishes generically into the Quot, hence totally by parameter flatness. This is the same reduced-quotient specialization mechanism as F747, not an assumption of specialization commuting with duality.

The ambient of that side is \((\Lambda^2Q)^{2t-2}\), with first Chern coefficient \(4t-4\). Each actual term image has K-class \([Q]-[O]\) and c1=1. The Quot has rank zero and first Chern coefficient
\[
     4t-4-(3t-3)=t-1.
\]
By §1 its effective divisorial cycle is supported on the reduced quadric D alone (there can be additional smaller-dimensional torsion, which does not contribute to c1). Thus its coefficient is a multiple of 2. For even t, t−1 is odd, contradiction. This proves the claimed lower \(3t-2\).

## 3. What is required to upgrade this to full width eight

In a length-24 arc one may choose two B terms and a third distinct C term, quotient by their actual span/line over the generic field, and take flat Grassmann limits. The resulting masked limit has border rank at most 21. If its three cuts meet either displayed good condition it contradicts the present lemma. But the limiting cuts coming from those term factors need not be generic. In particular multiple term directions can coalesce to a single leading ray, and the plane limit of two can be a specified tangent direction. No inference that one good cut exists follows just from generic term spans. Proving that existence, or finding new lower bounds on the bad orbit cases, is separate work.
