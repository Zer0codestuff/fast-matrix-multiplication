# E01. Cubic obstruction for diagonal-sign-equivariant matrix multiplication decompositions

Let the coefficient field have characteristic different from 2; in particular this applies over Q, R and C. This theorem concerns a symmetry-restricted class of **exact** rank decompositions of square n×n multiplication. It says nothing about unrestricted tensor rank, border rank, binary schemes, or rank records. The existing local `fmm` work is primarily rational LITA restrictions and an independent grouped mod-4 lifting obstruction; this is a different restriction on global projective term orbits.

## Result

Use the trace form T(A,B,C)=tr(ABC). Let G be the simultaneous conjugation action of diagonal signs, of order 2^(n−1) after quotient by the global sign. Suppose the multiset of projective simple-tensor summand lines in an exact decomposition is invariant under G. Coefficients need not be prescribed by averaging. Then

    number of products ≥ (4/15) n(n−1)(n−2).

In particular there is **no subcubic exact rank** in this fully sign-equivariant class, even allowing arbitrary coefficient choices on the orbits and projective rather than literal term symmetry. A single orbit at most attains the upper support-to-cost ratio; the lower bound is not asserted sharp for a complete algorithm.

More generally suppose invariance only under a subgroup G0 of codimension c in G. The same proof gives

    rank ≥ n(n−1)(n−2)/M(c),
    M(c)=(15/4)·2^c for c≤5;   M(c)=c³−c for c≥5.

Thus preserving all but polylog(n) independent signs still prevents an exponent strictly below 3 in this exact class. The standard coordinate decomposition itself is equivariant, so this is not an inconsistent side condition.

## Proof: number of useful coefficients per orbit

Let H stabilize one projective term line and let d be its codimension in the full group G. Every factor line is individually stabilized by H (a nonzero simple tensor determines its factor lines), so each factor uses coordinate entries of a single H-character. The three characters are denoted a,b,c. Index vertices i have labels g_i in H*: take the restriction of the character e_i+e_1, so the off-diagonal coordinate ij has character g_i+g_j. Before restriction the vertex labels form an affinely independent set over F2; passage to H* loses precisely d dimensions on the complete affine span and at most d on any subset. Sign conjugation changes only signs of coordinates, not supports, so every line in one orbit covers the **same** set of possible ordered distinct-index monomials `A_ij B_jk C_ki`. A triangle covered by this seed necessarily has `a+b+c=0`. There are three cases:

1. **a=b=c=0.** All three labels of a triangle agree. A label class of size v consumes v−1 dimensions of loss; these inputs for different classes are independent. The maximal sum of v(v−1)(v−2) occurs by concentrating the loss in one class, since the increments of that polynomial are nondecreasing. Cap `(d+1)d(d−1)`.
2. **Exactly one character zero.** For example a=0, b=c≠0; two labels agree and the third differs by b. Relevant pairs of label classes are disjoint, and a pair of sizes x,y covers at most `xy(x+y−2)` ordered triangles. If ℓ such pairs occur with total v vertices, the H-labels have affine dimension at most ℓ (one translation for each pair plus one common direction). Thus `d≥v−ℓ−1=Σ(x+y−2)+ℓ−1`. A pair's contribution is ≤`s floor((s+2)^2/4)` for s=x+y−2, and this function is superadditive (the factor multiplying s is nondecreasing). Cap `d floor((d+2)^2/4)`.
3. **All characters nonzero.** They are distinct in F2 with c=a+b. Group label classes into affine squares of the span of a,b. In one square, as the first vertex label is varied, each choice gives a different triple of the four possible classes. With sizes x_1,...,x_4 (possibly zero), there are at most `Σ_(i<j<k)x_i x_j x_k≤v³/16` candidates, by averaging sizes at fixed total v. Ignore squares with fewer than three present classes, since they contribute zero. For ℓ remaining squares and total v vertices, projected affine rank is at most ℓ+1 (two common directions and ℓ−1 translations). Thus `Σ(v_square−1)≤d+2`. For x,y≥3, `x³+y³≤(x+y−1)³`, so concentrating this budget bounds the count by `(d+3)³/16`.

For full G the orbit contains `2^d` distinct lines. The maximum ratios of the three caps to `2^d` over integer d≥0 are respectively `15/4, 9/4, 2`; the first occurs at d=4,5. This follows by direct checks through d=5 and decreasing consecutive polynomial ratios thereafter. All `n(n−1)(n−2)` ordered distinct-index coefficients of T are nonzero and so must be covered by at least one orbit. Summing proves the bound, irrespective of any cancellations elsewhere.

For G0 of codimension c, the orbit cost is `2^(d−c)` with d≥c. If c≤5 the preceding ratio gives `M(c)`. If c≥5, the first cap `d³−d` dominates the others for every d≥c, and `(d³−d)/2^d` is nonincreasing starting there. Thus `M(c)=c³−c`.

`python3 -B sign_orthant_bound.py` prints the arithmetic certificate and checks the three support counts exactly on 3,780 label projections and 383,656 nonempty character cases. It does not enumerate algorithms or use network access. No originality/record claim is made. The natural next question is how much useful finite sign symmetry can be retained in an actual compressed construction; this result rules out keeping all of it, not other symmetry groups.
