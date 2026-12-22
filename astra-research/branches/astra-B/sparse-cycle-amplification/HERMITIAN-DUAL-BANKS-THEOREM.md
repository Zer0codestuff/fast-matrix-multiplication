# Two globally shared product banks for an affine-incidence mask

**Theorem.** Let q=r² be a square prime power. Multiply the
q²-by-2 array A by the 2-by-q² array B, returning exactly the entries
indexed by incidence y=ax+b between finite lines L=(a,b) and affine
points Q=(x,y) in F_q. There is a deterministic ordinary exact
bilinear algorithm over every associative unital data ring using
signed-ternary factors and at most

    (3q³+q²)/2 + 2q(q−1)(r−1)

ordered data multiplications. In particular its leading constant is
3/2, versus the pinned isolated-6-cycle construction's 11/6 for this
same operator at q=3^(2m). The relative product savings tend to 2/11.
The proof never takes limits of the data algorithm or computes in any
extension of its data ring. This is not a bound for unmasked dense MM,
a lower bound on arbitrary circuits or a wall-clock speed claim.

## 1. Involutive pairs on exactly the original output mask

Write bar(z)=z^r for the F_r-conjugate, Tr(z)=z+bar(z), N(z)=z·bar(z).
Each is strictly label arithmetic. Define colors in F_r by

    T(x,y) = −Tr(y)−N(x),       U(a,b) = N(a)−Tr(b).

For an incidence y=ax+b the difference d=U−T equals N(a+bar(x)).
Indeed add N(a)+N(x)+Tr(ax) and factor. Thus d=0 iff a=−bar(x).
These are the central edges: precisely one per line and one per point,
q² altogether. All others will be paired by paths. One can use the
following explicit routing, which needs no global cycle search.

Choose an arbitrary total order on labels. For each unordered pair of
distinct slopes choose its order a<c. Put x=−bar(c), w=−bar(a).
For each intercept b define

    L=(a,b),                   Q=(x,y),       y=ax+b,
    C=(c,e),                  e=y+N(x),
    P=(w,v),                  v=cw+e.

The three-path is L–Q–C–P. Its middle edge is the unique central one at
C and at Q, with y=cx+e because c=−bar(x). The two outer incidences are
different, and the endpoints L,P are nonincident:
v−(aw+b)=N(a−c)≠0 in F_r.
These are statements only about the finite label field.

For complete disjointness use the quotient by intercept/ordinate, with
edge positions indexed by (slope,abscissa). They are:
left outer (a,−bar(c)), middle (c,−bar(c)), right outer (c,−bar(a)).
Since z↦−bar(z) is a bijection, the central positions are the diagonal
after replacing abscissa x by its paired slope −bar(x). Each unordered
pair a<c covers both distinct off-diagonal positions exactly once.
Their intercepts range over all F_q as b does: left intercept b,
right intercept e=b+(a−c)x, a translation. This is enough for exact
global disjointness on every noncentral physical output. The q² central
outputs may appear as middle edges of arbitrarily many paths, but
are only computed and returned once.

## 2. Simultaneous sharing of center and terminal data products

Use the ordered signed identity of PRODUCT-IDENTITY-APPENDIX.md.
For each L–Q–C–P path, the three P0,P1,P2 are private. The two P3,P4
are the coordinatewise products of the input row and column at C,Q;
their sum is the desired central output, and their two separate values
can serve every path through that *same* central edge.

For terminal sharing fix the leaf L=(a,b). With d=N(a−c),
T=U(a,b)−d and P=(−bar(a),−bar(b)−T). In particular all paths with
same L and same d have exactly the same remote point P and the same
two H-products. To check the formula, (i) v−(aw+b) expands to
N(a)+N(c)−a·bar(c)−c·bar(a), and (ii)
aw+b+d = b−N(a)+d = −bar(b)−U(a,b)+d.
There are at most r−1 possible nonzero d per leaf slope, no terminal
keys for the last slope, and q intercepts per slope.
Every output leg in the overall bilinear expansion still has signed
coefficients: each shared gate occurs at most once in the local
formula for a given output, and the only repeated middle output is
emitted once. Product order A-before-B is preserved everywhere.

## 3. Falsification check of the cycle interpretation

Alternative description on the full physical output edges: for d≠0
let an edge (L,Q) map to (C,P) by sending point and line to their
polar mates at t=T(Q):

    C=(−bar(x), −bar(y)−t),    P=(−bar(a), −bar(b)−t).

This is exactly the same translation e=y+N(x). From the explicit
color formulas (U,T) maps to (T,T−d), with d unchanged. Hence applying
this map twice restores a and x and sends b,y to b+d,y+d. The even
period is exactly twice the characteristic: it takes precisely p
translations by nonzero d in characteristic p, and no odd iterate
can restore the pair of slopes (it swaps a with −bar(x)≠a). The cycles
are indeed even. The proof and replay do not merely assume a good
choice on these cycles: choosing the outer representative by the
order on a,c constructs and verifies the matching directly on the
quotient, and the intercept translation proves it on all outputs.

## 4. Replay and priority boundaries

See LEDGER-APPENDIX.md for exact gate accounting, data model,
finite fixtures and matched baseline. The q=81 replay checks all
531441 physical output assignments and evaluates all 531441 outputs
on noncommuting 2-by-2 integer blocks, in addition to the complete
local ordered-coefficient check. q=729 checks all 531441 quotient
positions before their proven affine lift. No dense matrix identity,
change in mask, approximate gate or parallel scalar product is
assumed for the product bound.

Same pinned operator: Zer0codestuff/fast-matrix-multiplication,
commit 458fcf82dcc4d3cf482bd939202715054240e3f7, file
astra-research/branches/ultra-five-square-lifting/integral-lita/synchronized-pencils/cycle-mask-review/README.md.
Background: Bini–Capovani–Lotti–Romani
https://doi.org/10.1016/0020-0190(79)90113-3;
Schönhage partial and total multiplication
https://doi.org/10.1137/0210032. The elementary Hermitian polarity
is not itself claimed new; it prices the terminal intersections
in this construction. The new comparison combines a BCLR-derived
exact tape, simultaneous sharing of its two pairs of common products,
and an explicit near-complete assignment in the same fixed mask.
Priority search is scoped and does not assert an exhaustive result.

Audit targets: (1) direct ordered product expansion and exact
route/sharing key translations, §1–2 and product appendix; (2)
quotient coverage, falsification of the cycle periods, and separate
private/central/terminal charges, §1–3 and ledger appendix.
