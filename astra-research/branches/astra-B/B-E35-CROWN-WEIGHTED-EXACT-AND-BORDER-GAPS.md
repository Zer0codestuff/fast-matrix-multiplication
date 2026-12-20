# Weighted crown: exact rank, its border gap, and uniform certificates

Let T_(l,p)=Σ_{i≠j}Π(a_i+b_j)+p Σ_i(Πa_i+Πb_i), with p a positive integer. The packet stands alone; these are not ranks for a full matrix multiplication. Over C and R:

- For l=4,…,9, border rank is exactly 3l+1 (13,16,19,22,25,28), for **every** positive integer p.
- For l=5,…,8, exact rank is exactly 3l+2 (17,20,23,26), for **every** positive integer p.
- For l=12, border rank is between 36 and 37 (uniform p); the exact rank is not settled by this argument.
- The ordinary rank lower applies also over Q, but real/algebraic upper bounds here are not rational upper bounds.

## Upper 3l+1 for ordinary real and complex border rank (all l≥4)

Use the three Lagrange orbits of length l with slope cubic P(t)=t³−ht²+kt−(λ+h−k)/λ, λ=l+p−1, and its exact binary mean residue (A,B,C,D). Solve the last apolar minor AC−B²=0 for k; the recorded denominator is N=l²+lp−4l−3p>0. The residue then equals A(x+(B/A)y)³ plus exactly

    l³ p · Q(h) y³ / [(l+p)(h+l+p−3) N],
    Q(h)=h²+(3l+2p−6)h+2l²+3lp−8l+p²−6p+9.

At h approaching either real root h0 of Q, this error tends to zero, since h0+l+p−3=(−l±√(l(l−4)))/2≠0. The slope polynomial at the boundary factors exactly as

    [t²+(l+p−2)t+1] · [t−h0−l−p+2].

The first factor has two real distinct roots; the last root satisfies t²+(l−2)t+1=0 and is distinct from both (p>0). Thus the three slopes remain real and distinct on a real punctured interval. The weight resultant of P with N(t) is a nonzero constant times Q(h) on the chart, so it only vanishes at the removed boundary. The 3l+1 approximating tensors converge to T, even though individual terms may diverge. Exact factor and residual checks in construct_crown_weighted_border3l_plus1.py and B-E35-CROWN-WEIGHTED-BORDER3l-PLUS1.json. This is not a rational border algorithm in the arithmetic sense.

## Uniform border lower (l=9, and l=12 extension)

For l=4…8 the exact integer-weight Koszul minors already give ≥3l+1. For l9 use the explicit duplicate-label projection minor of size162; its determinant is a degree54 integer polynomial with no positive integer root. For l12 the corresponding minor is 210, degree78, again no positive integer root. A duplicate-label projection means two specified A projected columns equal and the same two B projected columns equal; label permutation gives any pair, with a nonempty open set having the same needed Kruskal/Koszul rank bound.

Suppose a border chart with r0=162/6=27 (or for l12, 210/6=35) existed. At the target each of these flattenings has rank exactly 6r0 (or already obstructs), and the generic approximants have that maximal flattening rank. Hence the image of each rank-one summand lies in that of the corresponding approximating flattening. The resulting equations are bilinear in two factors and continuous/rational in the Grassmannian of images. At the symmetric limit, the universal wedge maps evaluate them to all proj(a)∧proj(c) constraints (and their cycles); allowing generic projections forces all distinct-mode diagonal minors. In degree (1,1,1), modulo these diagonal minors, one has just Sym³ of the concise factor space.

For a duplicate pair, take the four known local Koszul kernel vectors at one name and their negatives at the other. The aggregates cancel. Their remaining wedge restrictions supply explicit quadratic relations. For the two labels i,j and a third k outside them, put d=A_i−A_j, e=B_i−B_j, a=A_k, b=B_k, x=A_i+A_j−2a, y=B_i+B_j−2b, g=l+p. Exact coefficient extraction in the local kernel gives

    ad=be=0,  d(x−y−gb)=0,  e(x−y+ga)=0,
    ea+d(b+y)=0,  e y−b d−(g−1)a e=0,

and the color-swapped versions. Differences across choices of k give the indicated four-label rectangles. All are literal saturated bilinear constraints after the diagonal identification, not just pointwise consequence.

Multiplying these quadrics by each missing factor coordinate yields relations in degree (1,1,1). At l9 the constant relations have rank 1100 (cubic dimension1140), and a constant 20-minor in the 40-dimensional quotient survives at every g; Hilbert quotient≤20<27. At l12 the constant relations have rank 2548 (cubic dimension2600), and a constant 18-minor in the 52-dimensional quotient survives at every g; quotient≤34<35. These are exact checks: the initial modular nullspace is reconstructed and verified against every raw constant generator, and remaining minors interpolated with known degree bound and factored. Files B-E35-CROWN{9,12}-WEIGHTED-DUPLICATE-UNIFORM-{RANK,HILBERT}.json.

Thus equation rank at the limit is so high that the quotient of trilinear forms has dimension less than r0. Equation rank cannot decrease at the generic point of the approximating family. But there the r0 rank-one tensors must be linearly independent (even a dependence reduces the product count below the observed saturated Koszul rank), so they require quotient dimension at least r0. Contradiction. Unlike an assumption of stable spans of point-schemes, this argument uses only rank of homogeneous equations in the actual tensor degree.

## Ordinary exact lower 3l+2 for l=5…8

Suppose rank ≤3l+1. Uniform ranks of *duplicate* Koszul projections are at least 91,111,130,146 respectively (explicit no-positive-integer determinant roots in the RANK files just cited with l=5,6,7,8). The difference from 6(3l+1) is at most 5. The same Sylvester and universal-wedge proof as in B-E35-CROWN-UNIFORM-SATURATION-AND-LOCALITY.md forces every term symmetric; once symmetric, the image-space slack is at most floor(5/2)=2. The duplicate-pair kernel has rank three against a projected factor with a fifth component and a nonzero pair difference (same four-vector proof with l replaced by g=l+p). Hence each factor is localized on only one name (mean plus that name's centered colors). The needed binary centered and mixed dyads force at least three terms per name, regardless of field.

Regular names with three terms have distinct centered slopes, same slope in each leg and forced shift coefficients. Their palettes must agree because the two-means/one-centered moments have to be constant across names. For the x-mean shifts a_t (A=n+l), the zeroth moment of w a² is

    (g−1) [1+l²/(g Δ)],  Δ=(g−2)h+k+g²−4g+3.

It fixes Δ, and the coefficient of h in the first moment once Δ fixed is l²(g−1)/(g Δ) ≠0. Thus h,k and the palette are fixed. In the infinite-slope case the zeroth moment is g−1, disjoint from finite palettes; the first is −1+l²(g−1)/(g(g−2+r+s)) determining the sum of the two remaining slopes r,s (whose product is determined by the centered moments).

With at most one extra term, either the mean residue has rank ≤1 directly or one exceptional name has four terms. There is no nondegenerate rank-one mean residue even over C: the finite-slope minor elimination forces Q(h)=0 or h=−l−p+3; the former makes the weight resultant zero and is not on the defined chart, the latter fails the other minor. The one-/two-infinite-or-zero boundary cases are ruled out directly by the mean apolar minors, as in B-E35-WEIGHTED-CROWN-ORBIT-BOUND.md (the displayed nonzero minors and coefficient contradictions do not rely on irrationality).

In the exceptional-name alternative its local four-variable cubic must be exactly three regular-palette cubes plus the same global binary mean residue. The three regular linear forms m_i are independent: otherwise their two mean shifts would be linear functions of the centered colors and the one-mean slices could not enlarge the two-dimensional centered pair span to dimension three. The binary residue is concise (not a single cube), and a contraction vanishing on this entire four-variable local tensor must vanish on all m_i by restricting its matrix to binary centered variables (three independent dyads), then also on both means. Hence the local tensor is concise in four variables.

If it were four symmetric terms, their factors would be independent. Contract in the two-dimensional subspace where both means vanish. The generic result has rank3 and common kernel, seen from the three regular cubes, so exactly one of the proposed four factors is identically zero on that contraction subspace. The other three lie in the same three-dimensional form span. Choose two contractions there with distinct generalized eigenvalue ratios, possible since the three slopes are distinct. Their simultaneous diagonal rank-one spaces fix the three forms to the m_i rays. Their weights cannot alter a pure mean cubic because differentiation along the same contraction space gives independent m_i². The residual would therefore have to be the single fourth cube. Contradiction.

For an exact real upper 3l+2, the separated binary residue in the earlier anchor-conic formula has positive apolar discriminant for small nonzero z: it is a nonzero square factor times p(K−4l−3p−K z²), with K=(l−3)p²+(2l²−8l+3)p+l(l−1)(l−4) and K−4l−3p>0 for l≥5,p≥1. Avoid finitely many coinciding slopes or zero weights. Thus two real residual cubes suffice, exactly. No rational upper is asserted without the separate rational conic check.

## Rational attainment and guarded 20³ replay

For (l,p)=(5,2), slopes -16/5 and -22/5 in the anchor chart give a Q decomposition of length 17, verified on all 1000 coefficients. This attains exact rank, and is one product shorter than the previous rational decomposition of this packet. See B-E35-CROWN-WEIGHTED-RATIONAL-RANK3l-PLUS2-d12.json.

Three such packets in the d10,m3,l5 guarded, adapted cyclic-square construction give 2932 rather than 2935 products. Both versions use exactly the same 87 omitted coordinates per leg (the masks appear in the certificates; their target uses the resulting projected tensor), same basis, and same finishing compression [30,15,0,0,0,0]. Both pass 64,000,000 exact coefficients and three extra block checks. The stronger lower-product witness has larger scalar denominators, so this is not an arithmetic-cost or timing result. B-E35-OVERLAP-CROWN-l5-p2-20cubed-MATCHED.json records the comparison. Replay 'replay_E35_opposite_biflag_overlap_rational_crown.py 10 3 5 1 1 1 1 {1,2}' with the branch Python environment and sibling E imports.

**Extension:** B-E35-CROWN9-WEIGHTED-EXACT-RANK29.md closes exact C/R rank 29 at l=9 for every positive integer p using simultaneous duplicate-label projections and a refinement of the slack-six symmetry argument. Q lower29 follows; no uniform Q upper29 is claimed.
