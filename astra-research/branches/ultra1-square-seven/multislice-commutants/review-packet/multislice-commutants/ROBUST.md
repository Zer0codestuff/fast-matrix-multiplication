# Linear loss is necessary to restore near-full local output width

Use the [six-slot ordinary chart with arithmetic period d](../block-selectors/REFUND-PERIOD.md). Suppose an exact fixed-chart no-helper refund has \(w=2s-\delta\) independent input coordinates on each side and some output functional whose pairing on those new coordinates is unimodular. In particular this covers an ordinary extra rectangular product with equal outer sides, without imposing nondegeneracy or unimodularity on that selector on the entire source. Its output flattening rank over the fraction field is at most
\[
             \max(s^2/d,\,2s\delta)+12s\delta .
\]
This is a robustness bound on exact mixed annihilation in this old chart, not an unrestricted matrix multiplication bound.

## Geometric multiplicity forces a residue rank defect

First consider any regular (fraction-field invertible) selector blocks \(X,Y,Z=2X+MY\) over \(R=\mathbb Z((t))\), and put \(C=X^{-1}Y\) over its fraction field \(K\). Let \(f\) be an irreducible factor of \(C\), of degree \(e\). If \(e\) is not divisible by the period \(d\), some maximal ideal and an extended discrete valuation on the splitting field must give unequal valuations on \(1,\lambda,2+M\lambda\) for an eigenvalue \(\lambda\) of \(f\). Otherwise both \(\lambda\) and \(2+M\lambda\), including their conjugates, would be units at every extended valuation. The monic coefficients of \(f\) would lie in \(R\) (intersect its DVR localizations), and both norms would be units of \(R\). But the norm of \(2+M\lambda\) is congruent to \(2^e\bmod MR\), so the coefficient of its first term would force \(2^e\equiv\pm1\bmod M\). This contradicts the selected period. We use ordinary [extension of a DVR to a finite field extension](https://stacks.math.columbia.edu/tag/00PH); residue rank does not change upon extending a residue field. There is no assumption of separability in a residue field: the starting fraction field has characteristic zero.

Let \(W\) be the geometric eigenspace at such a valuation. Its intersection with the valuation lattice is saturated, so has independent images modulo the uniformizer. On \(W\) the three blocks act as \(X,\lambda X,(2+M\lambda)X\). The block with higher coefficient valuation is a positive-valuation scalar times a block that maps the integral lattice into itself. It therefore maps that entire \(W\)-lattice into the maximal ideal lattice and has residue corank at least \(\dim W\). Thus a bad factor's geometric multiplicity is at most the maximum residue corank of the three blocks.

In a primary summand of dimension \(s_f\) and geometric multiplicity \(k_f\), the centralizer has dimension at most \(s_f k_f\): the module is generated over \(K[x]\) by \(k_f\) cyclic generators. For good factors, \(k_f\le s_f/d\); for bad factors \(k_f\le q\), a uniform bound on the residue coranks. If total good dimension is \(u\), the total centralizer dimension is at most \(u^2/d+q(s-u)\), hence at most \(\max(s^2/d,sq)\) by convexity. This uses geometric, not algebraic multiplicity, so long nilpotent chains do not create an exception.

## An arbitrary chosen anchor can be singular

For the given unimodular width-\(w\) refund slice, write its three original \(s\)-by-\(s\) blocks as \(X_0,Y_0,Z_0\). In any residue field, and also over the fraction field, denote their coranks by \(x,y,z\). The single-slice rank argument gives
\[
     \delta\ \ge\ 2(x+y+z)-2\min(2z,x+y).
\]
It follows that \(z\le\delta/2\) and \(x+y\le\delta\). Let \(k\) be the largest corank over the fraction field. Then \(k\le\delta\).

Pick one integral matrix \(H\) of rank at most \(k\) such that all of
\[
       X_1=X_0+H,\quad Y_1=Y_0+H,\quad
       Z_1=Z_0+(M+2)H
\]
are fraction-field invertible. Such a choice exists: substitute a generic \(s\times k\) matrix times a generic \(k\times s\) matrix for \(H\). Each determinant polynomial is nonzero individually because its original matrix has corank at most \(k\); the product is nonzero and can be evaluated on integer parameters away from zero. The substitution preserves the exact old-old identity. Each new block has residue corank at most \(\delta+k\le2\delta\), by the elementary rank perturbation inequality. Thus its full compatibility algebra, over the fraction field, has dimension at most \(\max(s^2/d,2s\delta)\).

It remains to compare old-new annihilator conditions. The source pairing change is a scalar block diagonal pattern tensored with \(H\), since the same perturbation is used in each linked block. Its contraction with either old input bank has rank at most \(2k\). The original span of the old and new right spaces has dimension \(4s-\delta\) and belongs to the old anchor annihilator. Its intersection with the new anchor annihilator has codimension at most \(2k\) inside it. The same reasoning applies on the left. Hence any original compatible output selector satisfies the new full-compatibility equations on left/right subspaces missing at most \(\delta+2k\) dimensions on each side of the new annihilators. Restoring those constraints removes at most \(4s(\delta+2k)\le12s\delta\) scalar linear degrees of freedom: there are \(2s\) contracted old coordinates on each side. We only upper-bound the raw selector dimension, so no injectivity of output extraction after cutting constraints is needed. This completes the bound.

For an extra \(\langle p,2,p\rangle\) let \(\delta=2(s-p)\). Its \(p^2\) output dimensions are independent. In particular \(p=s-o(s)\) is impossible for a period \(d>1\) as \(s\) grows, even though \(p=s\) works at every prime localization. For \(d\ge9\), the displayed bound implies \(p\le 29s/30\): put \(\eta=\delta/s\), bound \((1-\eta/2)^2\) below by \(1-\eta\), and consider separately \(1/d\) or \(2\eta\) as the maximum. These constants are not asserted sharp.

## Sharp asymptotic capacity at negligible width deficit

Fix a clock parameter with period \(d\), and write \(s=kd+r\), \(0\le r<d\). Use \(k\) copies of the admitted companion and one cyclic remainder of width \(r\). On the good sector take the whole centralizer output, of dimension \(k^2 d\). If the remainder is present, take the split \(2r-2\) ordinary dot from the previous period theorem and optionally its one output. All new selectors and new input maps act separately on their sectors. The ordinary original product still uses all physical row/column coordinates: source products in cross-sector positions contribute to that old product but have no extra selector. Thus one obtains a unit paired width \(2s\) at a multiple of \(d\) and \(2s-2\) otherwise, with at least \(k^2d\) extra output dimensions. Both widths are already optimal for a unit dot slice on this chart.

Consequently as \(s\) grows with fixed \(d\), the maximum possible output dimension at any essentially full width \(2s-o(s)\) is asymptotically \(s^2/d+o(s^2)\), whenever one allows the two-coordinate deficit at inadmissible sizes. The robust bound gives the upper, and the displayed construction gives the lower at maximal feasible width. If a smaller prescribed width is desired, restrict paired identity coordinates equally on both sides; a loss of \(j=o(s)\) coordinates removes at most \(O(sj)\) independent matrix slice entries. Locally at every prime the ratio is instead one: the full \(s^2\) extra outputs are achievable. This is an asymptotic arithmetic capacity ratio, not just a finite-size divisibility exception.

The mixed-sector tape at \(s=14,d=4\) gives 36 coefficient-order outputs from three good packs plus one remainder dot output, at width 26. It is included in the independent Laurent replay.

The exact integer regression in robust_audit.py checks 245 residue cases and 26 pencil commutants, with 10 singular anchors; test cases include an admitted repeated simple factor, a mixed good/bad pencil, a long bad Jordan chain and a nonintegral repeated root. The proof, not these finite examples, covers all maximal ideals, extended valuations and arbitrary Laurent selectors.
