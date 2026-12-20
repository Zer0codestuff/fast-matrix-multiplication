# Five active gates are enough, and necessary, for a delayed full free refund

The exact period construction in [REFUND-PERIOD.md](REFUND-PERIOD.md) used six active gates. Five are sufficient for an unbounded delay, and fewer cannot give any block-size activation of a zero-paid nondegenerate pairing on a fixed two-input, two-input chart. A concrete five-gate ordinary dot chart below has **exact minimum auxiliary block size 420** for its full free refund. Its five left rays and its five right rays are all distinct. We fix the old chart and require exact old-old/mixed cancellation, as in the six-gate result.

## Five-gate family

Let \(M=3^e\) for \(e\ge1\) and exclude \(M\equiv4\bmod7\). Set the first and second slot rays equal:
\[
 a_1=(1,0),\quad a_2=(0,1),\quad a_3=(1,2),\quad a_4=(4,1),\quad a_5=(2,M).
\]
The output coefficients \((M-17,\,8+4M-M^2,\,-2-M,\,1,\,1)\) are all nonzero and satisfy \(\sum c_i a_i a_i^\mathsf T=I_2\). Thus the chart is a genuine ordinary length-two dot product.

After enlargement by an arbitrary physical row and column size \(s\), let \(X,Y,Z\) be the selector blocks for slots 3, 4 and 5. The off-diagonal entries force \(X+2Y+MZ=0\). The two axis blocks are then forced to be \(-14Y+(M-4)Z\) and \(7Y-(M^2-4M)Z\). Having every block invertible is, after right-normalizing \(Y=I\), precisely the requirement that a matrix \(W=ZY^{-1}\) and all three linear matrix expressions at the points
\[
  (2,M),\qquad (14,4-M),\qquad (-7,M^2-4M)
\]
have unit determinants over \(R=\mathbb Z((t))\). Each point is primitive: \(M\) is odd, \(M\ne0,4\bmod7\), and \(M-4\) is odd. Determinants of \(2I+MW\) modulo \(M\) give the lower condition \(3^{e-1}\mid s\), even for arbitrary Laurent blocks. At least one finite size always exists. Apply [Skolem's primitive-polynomial unit theorem](https://www.cs.tau.ac.il/~jarden/Articles/paper74.pdf) to the product of \(z\) and the three primitive affine polynomials; the product is primitive by Gauss. It gives an algebraic integer whose four values are algebraic units. Their inverses are integer polynomials in the corresponding values, so the regular representation of its monogenic order gives the required finite unimodular matrices. The classical existence theorem is not a degree bound and is not asserted as new.

## Full refund requires truly unimodular blocks

Over a field, group the ray labels into projectively equal classes. If the pairing has block deficiencies \(\delta_i\), the rank of the refund is at most \(s-\sum_i\delta_i+u+v\), where \(u,v\) are the losses of the old left and right pairing ranks from \(2s\). A basis pair of rays gives \(u,v\le\delta_i+\delta_j\). If at most two labels live in any class, after removing any selected label the other four can be partitioned into two basis pairs. If the removed label is singular, summing these inequalities keeps the refund strictly below \(s\).

In residue characteristic other than 2, the displayed five rays have class size at most two. The only possible triple involving both \(a_3,a_4\) is at 7 and would require \(M\equiv4\bmod7\); it was excluded. The axes and \(a_3\) are distinct, and the other possible coincidences cannot form a triple. In characteristic 2 the classes are \(\{1,3\},\{2,4,5\}\). If either minority-slot matrix is singular, \(X\equiv Z\) and the first axis selector block \(\equiv Z\) show that slot 5 in the majority is singular as well. Remove a singular majority slot; the remaining two pairs are again basis pairs. Thus a full refund of width \(s\) requires all selectors nonsingular in every maximal-ideal residue field of \(R\), hence unimodular. Conversely, if all are unimodular the ordinary perfect-pairing quotient gives exactly \(s=5s-2s-2s\) extra dot coordinates, with no paid helper.

## Arbitrary Laurent blocks reduce to a constant norm computation

Reduction of \(\det(2I+MW)\) modulo \(M\) fixes its Laurent valuation to zero. Reduction modulo 2 fixes the valuation of \(\det W\) to zero too. For each of the other points \((a,b)\), reduce modulo \(|a|\ge2\): \(\gcd(a,b)=1\) and the leading coefficient of \(\det W\) is a unit sign, so its evaluated determinant also has valuation zero. All four leading coefficients must be signs.

Write the homogeneous determinant as \(\det(xI+yW)\). Taking the degree-zero Laurent coefficient of each polynomial coefficient yields a homogeneous integral polynomial \(F(x,y)\) of degree \(s\), monic in \(x\), whose value at \((0,1)\) and at the three points is \(\pm1\). Conversely, any such polynomial is the homogeneous determinant of a constant companion and realizes the full refund. This reduction applies even if entries of \(W\) have arbitrary negative valuations or singular leading matrices.

At \(M=3\) the points are \((2,3),(14,1),(-7,-3)\). The provided degree-420 polynomial gives \(1\) at all three and at \((0,1)\). The independent checker excludes every positive size below 420. At size one it checks the two scalar possibilities. For each remaining size, write \(F=x^s+\sum_{j=1}^{s-1}f_j x^{s-j}y^j+\epsilon y^s\). Each desired signed evaluation first gives a divisibility test by \(ab\) at \((a,b)\); if it survives, divide by \(ab\) and test the degree-\((s-2)\) interpolation lattice. Modular dual vectors certify failure of every smaller possibility. This verifies the actual minimum 420, not merely a sufficient example or a search within a bounded coefficient box.

## The size-420 chart has exact period 420

The complete set of sizes with a full-width refund for \(M=3\) is the multiples of 420, not merely a set whose least element is 420. Let \(\epsilon=F(0,1)\) and let the three prescribed values be \(\sigma_i\). Reduction at the point coordinates shows that \(\sigma_1=(-1)^s\) modulo 3, \(\sigma_2=\epsilon\) modulo 14, and \(\sigma_3=(-1)^s\) modulo 3. At the third point modulo 7, \(\sigma_3=\epsilon\,4^s\); the element 4 has order three, and none of its powers is \(-1\). Thus \(3\mid s\) and all four signs agree. Modulo 40 the second point is 27 times the first, and \(27\) has order four modulo 40. Equal signs therefore require \(4\mid s\), so all signs are \(+1\).

Write the residual evaluations, after removing \(x^s+y^s\) and dividing by \(xy\), as \(g_i\). They must come from a homogeneous form of degree \(s-2\). At the second point \(g_2=-14^{s-1}\), which vanishes modulo 7. Modulo 7 the third point is a unit multiple of the second, so also \(g_3=(1-7^s-3^s)/21\equiv0\pmod7\). This forces \(3^s\equiv1\bmod49\). Since \(3^6\equiv43\bmod49\), it forces \(7\mid s\). Hence \(84\mid s\).

Finally all three point coordinates are units modulo 25. For \(s\ge84\), the sets of monomial values at the three points in degree \(s-2\) modulo 25 depend only on \(s\bmod20\): the monomial index runs through all classes modulo 20, and all relevant unit powers have period dividing 20. The normalized target values also depend only on this residue. The independent dual vectors modulo 25 for sizes 84, 168, 252 and 336 certify failure for their entire classes modulo 20. These are precisely the multiples of 84 not divisible by 420. The degree-420 companion attains each multiple by block direct sums.

The local scalar criterion detects none of this delay. For all family parameters and the prime 2 take \(W=t^{-1}\), since every coefficient of \(W\) in the three forms is odd. At 3 take \(W=t\), since all three constant coefficients are units there. For any prime at least 5 choose a constant residue avoiding zero and any of the at most three roots of the primitive forms. These give full-width scalar refunds at every prime localization.

## Why fewer than five slots cannot delay a zero-paid unimodular pairing

For two old rows per side and fewer than four slots, Sylvester rules out zero old-old payment under any nondegenerate source pairing. With four slots, if zero payment is possible at block size \(s\), the block-diagonal transformation identifies the enlarged old right subspace with the enlarged kernel of the old left map: these have the same dimension \(2s\). Work over the fraction field, but keep the block weights integral and unimodular.

Choose a two-label column basis of the right subspace. The same labels give a basis of the other subspace, since the block transformation is coordinatewise invertible. Normalize both scalar subspaces to identity on these labels. For each outside label \(j\) and basis label \(i\), that equality of enlarged subspaces now says \(b_{ij}D_jD_i^{-1}=a_{ij}I_s\). In particular the supports agree. Where the common entry is nonzero, \(D_jD_i^{-1}\) is a scalar ratio times \(I_s\), and that ratio is a unit of \(R\). Along the resulting bipartite graph, choose one block per connected component as a root; all other blocks are root times uniquely determined scalar unit ratios. Their consistency follows from the actual block matrices. These scalar ratios themselves give a valid size-one diagonal selector. Thus four-slot charts cannot have a positive minimum block size above one for this zero-payment model. The delayed five-gate family reaches the first possible slot count.

## Reproduction

Run python3 -B five_gate.py and python3 -B verify_five.py. The independent replay verifies the six ordinary base tensors, the degree-420 homogeneous determinant, and all smaller sign/degree cases by explicit modular lattice certificates. Report the other finite scouts only as scoped checks: in particular the first \(M=9\) pairwise survivor at 15,120 was not tested against the full lattice. No square rank or unrestricted exponent has improved.
