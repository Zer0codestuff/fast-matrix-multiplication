# D864–D865 — Native pairspans and no quotient-one refactor of the moving 24-packet

Let \(T_P\) be the 24-term subsum at the original DPS48 tape on the moving labels of D862, namely \(P=(0,3,4,7,9,11,12,15,16,17,19,22,24,26,29,30,33,34,37,39,40,43,44,46)\), zero-based. The remaining 24 slots stay fixed on the rational representative. This note concerns exact decompositions of **this summand**, not the full matrix multiplication tensor or arbitrary 24-slot choices. It certifies the following over \(\mathbb C\), and hence over \(\mathbb R,\mathbb Q\):

1. In any of its three native pairspans the only nonzero rank-one lines are the 24 native paired dyads, which are linearly independent.
2. In its UV pairspan, every nonzero matrix of rank at most two is supported on at most two native dyads.
3. Any exact decomposition of \(T_P\) with at most 24 nonzero terms which is different up to ordering and scaling has **UV exterior quotient dimension at least two** relative to the 24 native UV dyads. Hence no \(23\)-term repair in quotient dimensions 0 or 1. This is not a global lower bound of 24. A separate generic Koszul attempt on this packet only gave an unconditional lower of 20 and is not promoted beyond that.

## Matroid certificates for the rank-one and rank-two loci

Take paired factor columns \(U_i,V_i\) as vectorizations. For coefficients of exact support \(J\), the rank of the resulting paired matrix \(U_J\operatorname{diag}(c_J)V_J^\top\) is at least \(r_U(J)+r_V(J)-|J|\) by Sylvester's matrix rank inequality; the nonzero diagonal has full rank on J.

For every anchor pair \(I\) of label indices, and each of the three paired factor modes, the certificate partitions the remaining 22 labels into \(B_1,B_2\) so that the respective columns on \(I\cup B_1\) and \(I\cup B_2\) are independent. Independence is checked by exact finite-field rank modulo 1009 on common-denominator cleared arrays; it proves the same rank over characteristic zero. Given any \(J\) with at least two labels, choose \(I\subset J\) and restrict the partition. Then the Sylvester lower is at least
\[
 |I|+|J\cap B_1|+|I|+|J\cap B_2|-|J|=|I|=2 .
\]
This proves the first assertion and also independence of all the paired dyads (a nonzero coefficient relation would instead have matrix rank zero). The simple search initially found most witnesses, and exact matroid-union exchange completed the rest; only the final verified explicit partitions, not success of heuristic search, certify the result.

For UV, repeat with **every anchor triple** I. All \(\binom{24}{3}=2024\) exact partitions were found and checked. Restricting them gives rank at least 3 for every support of size at least 3, proving the rank-two support claim. In addition every four labels are independent in at least one of U,V, checked mod 1009: U itself suffices for 10,608 quadruples, V for the remaining 18. Every triple in both modes is independent; every pair of W factors is nonproportional (also known from D858).

## Exterior quotient-one exclusion

For any alternate decomposition, keep track of the UV dyads it uses. Native means proportional to one of the original 24; every other is exterior. They may be assumed nonzero, and any repeated projective dyad can be merged by summing its W coefficients. If their projected exterior span has dimension zero, each used dyad is in the native span and hence on a native line. Equality of the packet forces every native coordinate to appear since each original W factor is nonzero and the native dyads are independent. With at most 24 terms this is exactly the original decomposition.

If quotient dimension is one, normalize all exterior UV dyads to the same nonzero quotient vector, absorbing the scalar into their W factors. The difference of any two is of matrix rank at most two and is in the native span; by the second assertion it involves at most two native dyads. Fix one exterior dyad \(y_0\). We show that all differences from \(y_0\) are supported in one common set of at most two labels.

If a difference has support exactly \(P=\{i,j\}\), it is a rank-two matrix because both two-factor pairs are independent; its column and row spaces are exactly the two native planes. Since it is the difference of two rank-one matrices of rank two in total, the factors of \(y_0\) must lie in the two native planes. Any other difference with two-label support \(P'\ne P\) would force both factors of \(y_0\) into the same intersections of the corresponding planes. If \(P,P'\) meet in one label, triple independence forces the two intersections to be exactly the two lines of that native dyad, contradicting exteriority of \(y_0\). If the supports are disjoint, one of the two sets of four factor columns is independent (the 10,626-quadruple certificate), hence its two planes meet trivially, also impossible. A singleton difference outside P would force \(y_0\) to share a factor with that native line, since two rank-one matrices with rank-one difference share a row or column line. That line is outside the corresponding native plane by triple independence. Thus all differences are supported in P. If there are no two-label differences, each singleton difference instead requires a shared row or column line with \(y_0\). Pairwise independence of native factors permits at most one label for each kind, still giving the required common support.

Let f be the number of used native lines, and e the number of exterior terms. The original slice space is supported on all 24 native coordinates, while any alternate combination whose UV image belongs to the native span must use only the f lines plus the differences, supported in at most two more coordinates. Thus \(f+2\ge24\). If \(e=1\) quotient cancellation is impossible with nonzero W; hence \(e\ge2\). With at most 24 terms, this forces \(f=22,e=2\) and the two difference coordinates are exactly the two missing native labels. After normalization the two exterior W factors must be opposites for the projected quotient to vanish. Modulo the f native lines, their contribution then has third-leg rank one on the two missing coordinates, but the original two W factors are nonproportional and give third-leg rank two. Contradiction. The argument does not require the other pairings' quotient dimensions to agree or move in lockstep.

## Replays

- verify_D864_DPS48_packet_pairspan_rigidity.py / verify-D864-DPS48-packet-pairspan-rigidity.json: 276 anchored partitions in each of UV, UW, VW; positive witnesses only. Earlier random search incompleteness was resolved by matroid exchange.
- verify_D865_DPS48_packet_q1_barrier.py / verify-D865-DPS48-packet-q1-barrier.json: all 2,024 anchored triples and all 10,626 quadruples, SHA a4a8b51e...
- verify_D864_DPS48_arc_packet_koszul.py / verify-D864-DPS48-arc-packet-koszul.json: scoped rank lower 20 only, SHA 5f42e9b6....

