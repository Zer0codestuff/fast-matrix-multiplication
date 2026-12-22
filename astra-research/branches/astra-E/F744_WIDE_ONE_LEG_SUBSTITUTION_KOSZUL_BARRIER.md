# F744. At sufficiently long width, even one-leg ordinary substitution cannot improve the leading Koszul border lower

Private generalization of F739 using exact generic exterior ranks F740. Fix a,b≥2 and let q=a+b−1, δ=binom(q−1,a−1). For all sufficiently large t (an explicit computable threshold below), any ordinary single-leg border substitution, with arbitrary codimension, followed by any one projected ordinary Koszul flattening, certifies at most q t on full M=⟨a,b,t⟩. This covers any axis order for the substitution and for the exterior map independently. Ordinary substitution means codimension plus the minimum over *all* corresponding subspaces; it does not mean alternate constraints from an apolar scheme or multi-leg substitutions. This is a comparator theorem, not an upper bound on rank of M.

Consequently the F701 all-characteristic residue obstruction gives genuine improvements beyond this entire one-leg certificate family for arbitrarily large widths, independently of short-format literature. For each fixed a,b, the excluded class t not divisible by (a+b−2)/gcd(a−1,b−1) is infinite. F710 gives further excluded residues in its field scope.

## Quantities and threshold

There are finitely many short-leg exterior choices d≤ab,0≤p<d. Their **unrounded** ratios on one cell, except the balanced (d,p)=(q,a−1), are at most q−γ for an explicit γ=γ(a,b)>0. Compute γ as q minus the maximum of the exact ratios (1) of F740 for d≥q and the simple dimension caps for d<q. The cap for d<q is strictly below q. In the exact weighted-average formula for d>q, if any contributing grade p−j lies at a−1 then some neighboring grade also contributes with nonzero binomial coefficient (a,b≥2, d>q and this grade is strictly interior); its ratio is strictly below q. All other contributions are already strictly below q or zero. At d=q only a−1 attains q: the two distinct affine bounds by dimensions intersect there and their minimum is strictly smaller elsewhere. Thus γ>0. A universal ample sufficient threshold is any integer t satisfying

    t≥δ,
    γ t≥ max(a,b),
    q t/(ab+1) ≥ ab,
    (min(a,b)−1)t ≥ ab+max(a,b).

If d>ab is allowed as a target of an embedding rather than projection, discard the extra dimensions by decomposing the exterior powers; that ratio is a weighted average of ratios already covered. The algorithm referred to as "arbitrary projection" below uses a quotient no larger than the original leg.

## Substitution on the short leg

Write h for the codimension cut. For h≤min(a,b), the ordinary minimum may choose h coordinate deletions in distinct rows and columns. For balanced d=q,p=a−1, each affected input column y supplies an independent kernel vector in B*⊗Λ^p Q: its coefficient-image column spans at most a−1, so take a nonzero Ω of degree a−1 containing that span; y⊗Ω is killed. Thus rank loss at least ht from the potential q t δ, and t≥δ makes the rounded lower after adding h at most q t. Unbalanced exterior choices are bounded by composition with the original restriction and cost at most (q−γ)t+h after rounding, hence also ≤q t.

For h≥min(a,b), choose the deleted coordinates to include a complete row or column of size min(a,b). This lowers the sum of the two residual paired leg dimensions to at most q t. The ordinary dimension cap gives ratio≤q t·d/(d+1), d≤ab. The resulting drop is at least q t/(ab+1)≥ab, enough for all allowed h (even after rounding). Wedge on a long leg after any short-leg cut has dimension-sum cap max(a,b)t+ab−h, so after charging h it stays below q t by the threshold.

## Substitution on either long leg

Let s be its number of coordinates in one width cell, so s is either a or b. For codimension h=s m+j, 0≤j<s, delete m complete width cells and j coordinates of the next. The other long leg loses its coordinates in the fully removed cells by concision. A short-leg exterior test with unbalanced d,p is capped by (q−γ)(t−m) on the surviving width (ignore the partial cut), and the paid h leaves deficit at least

    (q−s)m + γ(t−m) − j ≥ 0,

where q−s≥1 and the threshold γ t≥s suffice (if γ>1 use t≥s, which also follows from the dimension threshold). For balanced d=q,p=a−1, use tensor block decomposition by width. The partial cell loses a fraction j/s of either its source or target dimension; its rank/δ drops by at least j q/s≥j. Each completely removed cell contributes zero. Therefore the rounded cap plus paid h stays at most q t. If j=0 there is simply no partial cell. This uses the numerical source/target imbalance at the partial cell, not a purported exact rank there.

If instead exterior is on the other long leg, the sum of the remaining legs is≤ab+st−h; add h, still≤q t. For exterior on the same long leg that was substituted, let v∈{a,b} be the opposing width multiplicity. The sum-of-dimensions cap plus h is ≤ab+v(t−m)+s m+j ≤ ab+max(a,b)t+s−1 ≤q t by the stated threshold.

These explicitly chosen adversarial subspaces bound each minimum defining ordinary substitution. They do not describe the actual substitution spaces of a rank-optimal border decomposition, which is exactly why this is a barrier for the ordinary minimum-based method rather than for refined apolarity constraints.

## Attribution and use

Landsberg–Ottaviani's balanced projected lower and Landsberg–Michałek's Young-diagram substitution lower remain the foundational constructions. This is about their single-exterior/minimum-based certification scope in the long-width regime. F739 gives much sharper thresholds for (6,6,270) and (8,8,3458) via the actual unbalanced caps and there already proves all one-leg comparators. No alteration to the independent F701/F710 geometric arguments is used.
