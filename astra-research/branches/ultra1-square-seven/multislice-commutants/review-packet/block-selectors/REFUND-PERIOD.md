# The exact free-refund width can be periodic in the matrix block size

**Result.** A fixed six-gate integral chart for an ordinary length-two dot product has pairwise distinct left rays and pairwise distinct right rays. Enlarge each source gate to a physical outer product \(\langle s,1,s\rangle\). Holding this old encoding fixed, the largest extra ordinary dot product recoverable from a single output selector with **no paid helper** has width \(2s\) at block sizes divisible by \(d\), and width \(2s-2\) otherwise. This is for exact old-old and mixed annihilation, the usual fixed-chart one-slice compression. The statement allows even singular source pairings and arbitrary Laurent row maps. With coefficients of \(O(e)\) bits one can take \(d=3^{e-1}\), for odd \(e\ge3\), although a scalar selector attains the full local width over \(\mathbb Z_{(p)}((t))\) for every \(p\).

This is a fixed-chart arithmetic obstruction to the full free lunch in [Alman–Li, Theorem 17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html), not an obstruction to unrestricted matrix multiplication or to other old charts, output-slice spaces, or approximate mixed annihilation.

## Chart

Choose \(M\ge17\) odd with \(M\equiv2\) or \(3\bmod5\), and choose \(\delta\in\{1,-1\}\) so \(x=-(M+2\delta)/5\) is integral. Put \(y=2x+\delta\). Use the following six dyads:
\[
 D_1=E_{11},\quad D_2=E_{22},\quad
 E=-\mathbf1\mathbf1^\mathsf T,\quad F=(1,2)^\mathsf T(x,y),\quad
 D_5=2I+E,\quad D_6=MI+F .
\]
They are rank one, with factorizations \(D_5=(1,-1)^\mathsf T(1,-1)\) and \(D_6=(y,-x)^\mathsf T(-2,1)\). The first four are an integral basis of the two-by-two matrix space: the determinant of their off-diagonal \(E,F\) projection is \(y-2x=\delta\). The left rays are the axes and slopes \(1,2,-1,-x/y\); the right rays are the axes and slopes \(1,y/x,-1,-1/2\). For \(x\le-2\) these are distinct in their respective families. Output coefficients \((-M-1,-M-1,-1,-1,1,1)\) give exactly \(I\) and are all nonzero.

The old six-gate outer-product enlargement computes the ordinary product \(\langle s,2,s\rangle\). Any source output selector gives a diagonal bank of six matrix blocks, with no restriction on these blocks except the exact required cancellation. Since the first four dyads are independent, zero old-old payment forces the selector blocks, in order, to be
\[
 (-Z,-Z,-X,-Y,X,Y), \qquad Z=2X+MY .
\]
If all three blocks are unimodular over \(R=\mathbb Z((t))\), the determinant comparison modulo \(M\) from [the block-size proof](CHECKPOINT.md) shows that the normalized width can be \(2s\) only if \(2^s\equiv\pm1\bmod M\). This holds exactly for multiples of \(3^{e-1}\) when \(M=3^e\). Other explicit instances include \(M=17,d=4\) and \(M=33,d=5\), using \(M=2^d+1\). The [companion construction](CHECKPOINT.md) attains each admitted size. Over \(\mathbb Z_{(p)}\), the three blocks already have scalar unit solutions, by taking \(X=1,Y=\pm1\) and choosing the sign so \(Z\not\equiv0\bmod p\).

## No singular or nonunimodular bypass

Work first over any field obtained by reducing the coefficients. Write \(\delta_X,\delta_Y,\delta_Z\) for the deficiencies of the three selector blocks, so source pairing rank is \(6s-2(\delta_X+\delta_Y+\delta_Z)\). Let the old left and right pairing ranks be \(2s-u,2s-v\). On both sides the two original axis blocks give a basis and each has block weight \(-Z\), hence \(u,v\le2\delta_Z\). The left \(E,F\) rays form a unit basis and the right \(D_5,D_6\) rays form a unit basis, so both also satisfy \(u,v\le\delta_X+\delta_Y\). These estimates are valid in every characteristic. After passing to the perfect pairing modulo its radicals, the two old images are orthogonal; restriction to their opposite annihilators has rank source pairing rank minus their two dimensions. Thus the refund rank is at most
\[
 2s-2(\delta_X+\delta_Y+\delta_Z)+u+v .
\]
If any selector block is singular, this is at most \(2s-2\): when \(\delta_Z>0\) use the second bound on \(u,v\), and when \(\delta_Z=0\) use the first. Over \(R\), any determinant that is not a unit vanishes in some maximal-ideal residue field. An exact unit dot refund would retain its width in that field. Therefore even singular or fraction-field nonsingular but nonunimodular choices cannot yield \(2s\) or \(2s-1\) if the divisibility condition fails. At all choices the same dimension calculation gives at most \(2s\).

## Sharp below the threshold

At a nonadmitted size take \(X=I,Y\) the cyclic shift, \(Z=2I+MY\). The first \(s-1\) columns of \(Z\) span a primitive lattice; their two extreme maximum minors are \(2^{s-1}\) and \(\pm M^{s-1}\). The determinant \(2^s-(-M)^s\) is nonzero and, by the congruence obstruction, not a unit. Thus \(Z\) has exactly one nonunit Smith factor. For \(s=1\) take the same assertion with the empty prefix and \(Z=2+M\).

The two old restricted pairing maps are split epimorphisms: on the left use the \(E,F\) source sectors, on the right use \(D_5,D_6\), all carrying unit blocks. In the annihilator quotient, the remaining pairing retains exactly the nonunit invariant factors of the source pairing. Indeed, split off copies of the old left and old right spaces and their paired dual complements. In suitable bases the full pairing has blocks
\[
 \begin{pmatrix}I&0&0\\ *&I&*\\ *&0&Q\end{pmatrix},
\]
and the two identity blocks eliminate the off-diagonal entries by unit operations. Hence \(Q\), of size \(2s\), has the same two nonunit factors as the two \(Z\) source blocks. Choose its \(2s-2\) unit factors to recover exactly that width. At an admitted size all source factors are units, and the same proof recovers \(2s\). The Laurent rescaling of the new inputs by \(t\) and their output by \(t^{-2}\) gives the ordinary direct sum, with no paid helper.

## Reproduction and follow-through

Run python3 -B zero_refund.py, then python3 -B verify_zero.py. Six emitted no-helper tapes cover the admitted and inadmissible sides of the same three charts. Independent replay checks every one of their 205,856 leading Brent coefficients, all negative-degree cancellations, and 18 ordered noncommuting-block tests. A separate exhaustive finite-field scout covers 7,025 pairs of arbitrary small selector matrices, including 5,558 singular cases, and confirms the residue-field upper bound. These finite checks are not used in place of the proofs about all sizes and all residue fields.

The periodic widths do not improve the unrestricted scalar count of the ordinary product. A larger output-selector space, a different ordinary chart, or a method requiring only approximate mixed cancellation is outside the exclusion. No files outside the local research branch were published.
