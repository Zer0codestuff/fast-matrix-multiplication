# C1124. The uniform-gap (6,1) profile fails also for a scalar core triple annihilator

This closes the **entire uniform six-core gap chart** in C1107/C1123 by a finer two-dimensional flag test. The only possible multiheaded arcs now require common \((6,1)\) with genuinely different positive core gaps and \(r\le8D_{\max}\) by C1120. All-monoheaded arcs remain separate. No all-arc formal rank-eight claim.

Use C1123's local scaling \(0,D,2D,3D\) on the core, scalar normalization \(5D\), exact anchor \(g\) vanishing on the singleton, and the rank-six core common alignment modulo \(\varepsilon^s\), \(s=r+D>D\). Keep role A unchanged, and the anchored low covector exactly fixed in all roles. The two high local variables are named \(H_1,H_2\), from scales \(2D,3D\) respectively; their leading physical high images are \(y\in F\) independent of the pure-triple annihilator \(x\), and \(x\) itself. By the unit determinant and row comparisons in C1123, these physical residue images and scales are the same in all three modes. We now take \(x\) scalar. The anchored low physical field input \(y_s\) has \(\lambda(y_s)=0\), so \(y_s\in Ku^\times\).

## 1. The first high line is stable to order D

In the *ungauged* local tensor, the matrix of the anchored high-high contraction in any pair of modes has:
- \(H_1,H_1\) entry of order at least \(D\), simply from \(5D-2D-2D=D\) and regularity of the preceding scaled one-low/two-high block;
- the two mixed entries units, with the **same residue** \(\lambda(y_s y x)\ne0\) across orientations, since \(y\) is nonscalar and \(x\) scalar;
- the \(H_2,H_2\) entry regular (perhaps nonzero), by integrality of the local tape.

The aligned modes preserve the low space, and the first high line at residue since their first three leading rows were the same literal quadratic frame in C1123. Let \(\beta_B,\beta_C\) be the coefficients of \(H_2\) in the high quotient of the respective gauged \(H_1\) images. Both have positive valuation and their \(H_1\) coefficients reduce to 1. If \(e=\min(\nu\beta_B,\nu\beta_C)<D\), compare the order-e coefficient of the aligned tensor on the three placements of exact anchor \(g\) and two \(H_1\)'s. Low spills of either high argument land in the anchored two-low-full block \(O(\varepsilon^{r+D})\), hence do not contribute. The three order-e coefficients are a common nonzero factor times
\[
  \overline{\beta_B/\varepsilon^e}+\overline{\beta_C/\varepsilon^e},\qquad
  \overline{\beta_C/\varepsilon^e},\qquad
  \overline{\beta_B/\varepsilon^e}.
\]
Indeed the \(H_1,H_1\) entry begins at \(D\), and the quadratic spill from \(H_2,H_2\) starts at \(2e>e\). Symmetry of the aligned tensor mod \(\varepsilon^{r+D}\) makes the three expressions equal, forcing both residues zero, contradiction. Thus both high spills start at **order at least D**.

## 2. Next anchored alternating coefficient

Evaluate the aligned alternator on the exact anchor \(g\), the second low variable, and \(H_1\) rather than \(H_2\). The main physical scale is \(5D-D-2D+r=r+2D\); its alternating coefficient is a common nonzero scale times
\[
       \lambda\!\left(y\,(y_s\partial y_p+y_p\partial y_s)\right).
\]
Here \(y_s,y_p\) are the independent physical low field inputs annihilating the singleton and core head respectively, and the commutator coefficient is a nonzero element of \(Ku\). The displayed result is nonzero because \(y\) is nonscalar. As in C1123, an addition of the unscaled anchor to the second low variable is higher order, and any low spill of the high variable lands in the all-low scaled block (original order at least \(2r\)), hence is beyond this coefficient.

Only the possible \(H_1\)-to-\(H_2\) spill could appear at this exponent, since \(H_2\) carries one more negative \(D\)-scale. By §1 it starts at order \(D\), so all contributions from it come from the physical high \(x\) in a single fixed role at this coefficient. For each such role, swap the two remaining low assignments in the alternator: their leading low field maps have the same scales in all modes by C1123, and their difference is a scalar times \(\lambda(x(y_s\partial y_p+y_p\partial y_s))=0\), because \(x\in K\). Thus every possible spill cancels at exactly the order under consideration. Higher spills and higher true tensor coefficients cannot contribute at that order. The exact anchor kills the singleton throughout, including after the gauges.

This produces a nonzero alternating coefficient at \(r+2D\), while the aligned six-term tape alternates to order \(2(r+D)>r+2D\). Contradiction. Together with C1123 this resolves both possible projective classes of the annihilator in the uniform-gap chart.
