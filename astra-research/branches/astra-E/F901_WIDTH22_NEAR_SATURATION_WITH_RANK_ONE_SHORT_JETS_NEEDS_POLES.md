# F901. Near saturation, rank-one short jets still impose a pole obstruction

Private conditional criterion for \(r=3t+h\) terms, \(h\ge0\), in the full \(2,2,t\) tensor. It is not a rank lower for arbitrary arcs of that length: assume **all** primitive short determinants vanish through the full error order \(m>0\). This assumption is automatic only at h=0 by F851. With \(t-h>2h\), a necessary bound is
\[
                            P\ge m+\left\lceil {m\over 2h+1}\right\rceil .
\]
For \(t=8,h=1\) this gives \(P\ge m+\lceil m/3\rceil\) in the rank-one-short-jet chart of a possible 25-term algorithm. At \(h=0\) it agrees with F875's double-pole obstruction.

In fact for any integer \(d\ge0\) with \((2h+1)d<m\), at least \(t-3h\) terms must have primitive determinant order \(u_i\le P_i-m+d\). This count holds after any common order-m short quadratic repair, producing an individual-precision Hamming restriction. The bound is measured against each term's actual pole, not a common maximal one.

## Proof by partial completion and a minor obstruction to large kernel

Choose a common unit pivot, normalizing every primitive short pivot to one. The long INPUT and long OUTPUT pairing in the complementary normal block of the split cross correction is the **one physical label matrix** \(D_{\nu,u}\) from F887. Its minors of order \(2h+1\) vanish modulo \(\epsilon^m\) on the labels with \(P_i\ge0\). This proof needs the physical contraction statement, not an unsupported rank assertion for the full width tensor of overlaps.

Call label i good when \(u_i-P_i\ge-d\), including exact zero determinant. Partially replace only the good short factors by rank-one completions with the same pivot row and column. The difference on each such factor is exactly its determinant in the one complementary short coordinate. Every term with \(P_i<0\) is good; complete these terms first, absorbing their integral \(O(\epsilon^m)\) correction into the cross matrix \(F'=I+O(\epsilon^m)\). The remaining good-label correction has the form \(\epsilon^{-d}\mathcal C\Lambda\mathcal B\), with \(\Lambda\) integral diagonal (by goodness), and \(\mathcal B\mathcal C\) the corresponding principal overlap contraction. Consequently all size-\((2h+1)\) minors of
\[
                           N=\Lambda\mathcal B F'^{-1}\mathcal C
\]
are divisible by \(\epsilon^m\): replacing \(F'^{-1}\) by I preserves that congruence, and integral row scaling preserves the determinantal ideal. On the other hand a nonzero kernel of the completed cross matrix corresponds exactly to the kernel of \(\epsilon^d I-N\) over the fraction field.

If the latter kernel had dimension \(\ge 2h+1\), its saturated integral lattice would contain a split frame \(X\) of width \(2h+1\), with an integral left inverse Y. Then \(YNX=\epsilon^d I_{2h+1}\), giving a determinant of valuation \((2h+1)d<m\), impossible by Cauchy–Binet and the above minors of N. Thus the completed cross matrix has nullity \(\le2h\). But if the number of bad labels is b, its rank is at most \(r+b\) (one for a rank-one-short factor, at most two for each uncompleted short factor in this split cross flattening). Hence its nullity is at least \(4t-(3t+h+b)=t-h-b\), giving \(b\ge t-3h\).

The claimed maximum pole bound follows by taking \(d=\max(0,P-m)\): if \(P<m+\lceil m/(2h+1)\rceil\), every term is good by the hypothesis \(u_i\ge m\), and \((2h+1)d<m\), contradiction when \(t-3h>0\). This also covers \(P<m\); in that case one may directly test invertibility before using minors.

Finally any common short change congruent to identity through order m preserves the error, all scalar pole orders after unit renormalization, and the rank-one short jet assumption. Hensel as in F880 realizes a chosen quadratic difference in the determinant. Thus define \(k_i=\max(0,P_i-m+d+1-m)\). In the individual residue rings mod \(\epsilon^{k_i}\), the received normal word \(\det(A_i)/\epsilon^m\) has Hamming distance at least \(t-3h\) from quadratic evaluations. This is purely a necessary condition in the stated jet class; no claim that an arbitrary length-\(3t+h\) approximation admits its normalization.
