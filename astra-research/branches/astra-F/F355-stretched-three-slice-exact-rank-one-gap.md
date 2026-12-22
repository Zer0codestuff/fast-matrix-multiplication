# F355 — A one-product exact-rank gap for variable-stretched three-slice multiplication

Let \(L\ge2,d\ge1\) and
\[
  \mathcal A=\mathbb K[x,y]/(x^L,y)^{d+1},\qquad
  D=L\binom{d+2}{2},\qquad T=(I,M_x,M_y)
\]
over R or C. This is the 0/1 weighted-simplex stencil of F350 with weights x:1 and y:L. Its exact multiplication count obeys
\[
                         D+Ld\ \le\ \operatorname{R}(T)\ \le\ D+Ld+1 .
\]
The lower is a two-slice restriction (different from the nonidentity pencil of F354); the upper is an exact rational three-slice ray interpolator. The last one-product choice is **not resolved**. At the min border count D the exact sharp poles of F350 remain unchanged. This is a fixed-dimensional rank statement, not an unrestricted matrix multiplication bound.

## Lower: include the identity and the short-variable shift

As a matrix, \(Y=M_y\) decomposes by fixed x exponent. For each \(i\) with coarse index \(a=\lfloor i/L\rfloor\) (0 to d), chain y exponents are \(0,\ldots,d-a\). Thus Y has each Jordan length \(1,\ldots,d+1\) repeated L times. The exact two-slice pencil \((I,Y)\) has rank \(D+Ld\) by [Sumi–Miyazaki–Sakata, Theorem 3.6](https://arxiv.org/pdf/0808.1167): its unique eigenvalue has precisely Ld nontrivial Jordan blocks. The same lower follows from the divergent phase for this pencil in F340 (over C, hence also native real exact rank). Restricting T to those two slices cannot raise rank. F354's active pencil \((X,Y)\) has its own exact formula and different target; do not identify their two lower bounds.

## Upper: one zero-slope weighted ray saves L−1 high-degree interpolation coordinates

The input monomials are exactly \(x^iy^j\) of weighted degree \(i+Lj\le W=L(d+1)-1\), so the output of ordinary affine-linear multiplication is truncated at W to form T. Choose \(d+1\) distinct rational slopes \(c_0=0,c_1,\ldots,c_d\) and restrict polynomial functions to the weighted rays
\[
                     (x,y)=(u,c_i u^L).
\]
Distinct weighted degrees remain linearly separated by the powers of u. Below or at W the restriction is injective on each weighted-degree component: evaluation is a polynomial in c of degree \(\le\lfloor w/L\rfloor\le d\), and the powers of c are independent at the \(d+1\) distinct slopes.

The untruncated output lies in \(S+xS+yS\) where \(S\) is the space of input monomials. At weighted degree W+1 it has slope exponents \(j=0,\ldots,d+1\); the restriction image has dimension \(d+1\) (polynomials through degree d already span). The remaining L−1 possible weighted degrees above W+1 contain only terms from \(yS\): their slope exponents \(j=1,\ldots,d+1\) vanish at the zero slope and span dimension **d**, not \(d+1\). There are no higher output degrees. Therefore the exact restriction image has total dimension
\[
               D+(d+1)+(L-1)d=D+Ld+1 .
\]
Choose that many rational sample points on these rays giving independent evaluation on the restriction image. Finite construction: take \(W+L+1\) distinct nonzero rational u per ray, enough for univariate interpolation, then select an invertible row subset. Evaluate the affine linear input and the lower input polynomial at those points, multiply once per point, and interpolate on the restriction image. Different weighted degrees separate, so the uniquely identified portion through W is the desired actual output polynomial. This counts a fixed number of ordered real/rational products, with no bias; the same tape works over C. If all slopes were nonzero the count would be \(D+L(d+1)\), so the zero choice is material.

## Optimality within finite collocated affine evaluation, even on arbitrary point sets

Here both inputs in each product are evaluated at the **same finite affine point** (the straight or weighted ray restriction is not assumed). An exact decoder then requires evaluation E injective on the input space S (identity slice) and \(E(S)\cap E(\mathcal B)=0\), where \(\mathcal B=(xS+yS+S)_{>W}\) is the high-only space: the decoder must annihilate each of its monomials since it is a linear variable times an individual input monomial, truncated to zero. Repeated identical points can be removed within this architecture.

Let U be the highest L weighted degrees of S, from \(Ld\) through \(W\). Each has \(d+1\) monomials, hence \(\dim U=L(d+1)\); \(yU\subset\mathcal B\). On the subset of nodes with y=0, U evaluates to the span of at most L first-axis monomials (the x powers \(Ld,\ldots,W\)). Since E is injective on U, the evaluation of \(yU\) has rank at least \(L(d+1)-L=Ld\): the kernel of multiplying E(U) pointwise by y is contained in the L-dimensional subspace supported on those axis nodes. If the total count were at most \(D+Ld\), disjointness and dimension force \(E(\mathcal B)=E(yU)\). In particular \(E(x^{W+1})\) must vanish at every y=0 node. Such a node therefore has x=0, so every element of U already evaluates to zero there (Ld≥1). Consequently multiplication by y on E(U) now has *zero* kernel; this forces rank \(L(d+1)>Ld\), contradiction. Thus the exact evaluation algorithm above is optimal among **all** collocated finite affine point evaluations, without assuming the rays. The one remaining unrestricted rank possibility would need different factor forms, or another architecture such as jets. This is not a rank lower for arbitrary products, projective points at infinity, or noncollocated evaluations.

## Replay

Run `python3 f355-replay/verify_weighted_rays_and_pencil_count.py` for exact rational evaluation independence and ordered coefficients, tested through L=4,d=3. Exact pencil rank is classical; the narrow one-product bracket is the specific new target audit. No publication.
