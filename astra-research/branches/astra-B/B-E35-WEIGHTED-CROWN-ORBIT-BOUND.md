# Weighted crown: rational three-orbit decomposition and equivariant barrier

Let T_(l,p)=sum_(i≠j)Π(a_i+b_j)+p sum_i(Π a_i+Π b_i).
The polynomial of the symmetric tensor determines its full
trilinear coefficients by polarization. In this note p is a
positive integer and l≥3. Write a_i=x+u_i, b_i=y+v_i with
x,y the per-side means, and u,v summing to zero. Set L=l−1
and λ=L+p. The polynomial decomposes into:

- centred cubic λ sum(u_i³+v_i³) −3 sum(u_i²v_i+u_iv_i²);
- mean/centred terms 3x sum(λu_i²−2u_iv_i+Lv_i²)
  +3y sum(Lu_i²−2u_iv_i+λv_i²);
- mean-only cubic l[L(x+y)³+p(x³+y³)].

## Reproducible orbit construction

Take three distinct finite slopes t_0,t_1,t_2, roots of
t³−s_1t²+s_2t−s_3, where s_3=(λ+s_1−s_2)/λ.
This ensures the scalar moment sequence (λ,−1,−1,λ).
For each slope t, letting j,k be the other slopes, put

    n = −1+j+k+λjk,
    w = n/[(t−j)(t−k)],
    A = (L+j+k+λjk)/n,
    B = (λ+j+k+Ljk)/n.

When n≠0, each of the l terms of that orbit is
w Π(u_i+t v_i+A x+B y). The formulas are exact Lagrange
interpolation for the centred cubic and mixed quadratic
rows. The remaining binary cubic depends only on x,y.
Its rank is at most two over Q when the apolar discriminant
is a nonzero rational square (and, directly, for the zero
or pure-cube exceptional cases).

Anchor t_0=−1/λ, t_1=s, t_2=−(λ−1)−s and set
z=(2s+λ−1)/(λ−1). The binary residual discriminant is a
nonzero square factor times

    p[K−4l−3p−K z²],
    K=(l−3)p²+(2l²−8l+3)p+l(l−1)(l−4).

For l=3 this is exactly y²=3p[(p+2)z²−2(p+3)].
If 3p(p+2)=q², every nonzero rational u with
v=6p(p+3)/u supplies z=(u+v)/(2q), y=(u−v)/2.
Outside finitely many degenerate parameters all slopes
stay distinct and the binary residual has rank two over Q.
The positive Pell solutions (p+1)²−3k²=1 supply infinitely
many positive integral p: 1,6,25,96,361,1350,5041,… .
Exact 216-coefficient witnesses for the named weights,
also p=2 and p=24, are in B-E35-CROWN-3-WEIGHTED-11-EXACT.json.

For l=5 the conic at z=0 has y²=2p²(p+5). Thus
p=2u²−5>0 also gives an infinite positive integral family:
parametrize the conic by a line through (0,y), then take a
nonzero non-degenerate z. The resulting price is 17 products
rather than the previous 18-product higher-weight bound. Other exact
finite witnesses are saved for l=4,5,6,7,10 and various p in
B-E35-CROWN-ARBITRARY-Sl-CONIC-l10-p24-d20.json.
Individual files expand all (2l)³ coefficients over Q.

## A scoped optimality theorem for l=3

Consider rational decompositions whose projective rank-one
summands, with weights preserved, are permuted by relabelling
the three names simultaneously in all inputs. This is a fixed
S₃-equivariant restriction, not a restriction on tensor rank
in general. The possible nontrivial orbit sizes are 3 and 6:
an orbit of size 2 would have each rational factor line fixed
under a three-cycle (only rational cube root of unity is one),
hence in the two-dimensional mean space, where the full group
already acts trivially.

For a mean leg the required pair space is the span of the
two binary quadratic matrices

    [λ,−1; −1,L] and [L,−1; −1,λ].

The determinant of a pencil combination has discriminant
(λ−L)²[(λ+L)²−4], never a rational square for integral
λ+L≥5. Thus this two-dimensional pair space has no rational
rank-one line. Each orbit contributes at most one pair
matrix for that mean leg. Consequently one nontrivial orbit
is insufficient. In the possible 6+3+1 profile, the 3-orbit
must have means in all three legs, so each factor lies in the
+1 profile line of its transposition stabilizer on the centred
standard component; the pair contribution is rank one.
It cannot belong to the required pencil. This rules out
6+3+1 or smaller profiles involving an orbit of length 6.

The fully centred 2×2×2 coefficient tensor G_λ has rank at
least 3 over Q, since its apolar quadratic discriminant,
up to nonzero square, is (λ−1)²−4, nonsquare or zero with a
double root and not a pure cube. Thus at least three 3-orbits
are required if all nontrivial orbits have length three.
In the remaining competitor 3+3+3+1 all 3-orbits must
have means in every phase. If an orbit had zero mean in
one phase, the other two rank-one pair columns would
span the mean pencil, which is impossible. The centred
and mixed contractions in any phase together span the
three-dimensional symmetric pair space (adding the fully
centred slices changes pure-square coefficients by l).
Since exactly three pair dyads are available, each is in
that symmetric space. Its fixed two colour lines are then
proportional. Applying all three phases forces coincident
centred slope in every leg of each orbit. The mean shifts
are also forced, by exact rank three of the pair palette,
to equal those in the interpolation formulas above.

A remaining single fixed term requires binary residual rank
at most one. For three finite slopes, express the binary
coefficients by the t² coefficient of rational Lagrange
remainders modulo the monic slope cubic. Eliminating s_2
with the last apolar minor yields, with h=s_1, two necessary
factors

    (h+p) [h²+(2p+3)h+p²+3p+3] ,
    [h²+(2p+3)h+p²+3p+3]
      * [(p+3)h²+(2p²+9p+12)h+p³+6p²+15p+9].

The common factor has discriminant −3. At h=−p the
remaining factor is 3(p+3), nonzero. Denominator factors
are excluded by the distinct/nonzero orbit hypotheses.
An infinite slope reduces by colour swap to one slope
zero. In that case the first and last apolar minor
numerators have resultant a nonzero scalar times
p¹²(p+3)⁴, again excluding any positive p. The scripts
audit_cross3_S3_rank10_chart.py and
audit_cross3_S3_rank10_infinite_slope.py document the
symbolic algebra. This proves an equivariant ≥11 bound,
and equivariant equality for the explicit 11-product
weights. The unrestricted rank lower retained is 9,
from the separate exterior flattening polynomial minor.

## Physical installation

At l=3, p=2, all three tails in the overlap fixture shorten
by one: 28³ from 9,309 to **9,306** (same 63 holes per leg),
fully replayed on 481,890,304 exact coefficients plus three
dense blocks. The old matched local chart costs 9,555 and
the frozen macro-price dual is 9,648; neither comparison
is a lower bound over arbitrary algorithms. In the nested
fixture one weighted level shortens: 16³ from 1,757 to
**1,756** (54 holes, 16,777,216 exact +3); the macro partition
already costs 1,558. Certificates have suffix crown11.

### Further S4 equivariant barrier

For l=4, equivariant rank at least 14 over Q for every positive
integer p. Equality holds for the explicit p=12, z=1/3 chart.

This counts projective orbits of the full rational S4 name
permutation group. Size-two orbits cannot contain non-mean
factors: the stabilizer A4 is generated by order-three
elements, whose only rational eigenvalue of order dividing
three is one. Likewise an orbit-eight stabilizer of order
three fixes the standard-label line invariant under the full
three-label stabilizer, hence such an orbit actually has
at most four terms. An orbit of size twelve has at most one
fixed mean form in each phase, so adding a singleton cannot
generate the two-dimensional mixed pencil.

The fully centred color tensor G_λ needs at least three
rational rank-one terms, by its quadratic discriminant.
A length-four orbit contributes at most one such term
because the standard rep has just one invariant line under
its S3 stabilizer. Length-three orbit stabilizer preserves
a two-pair system (D8). Its only non-mean rational character
line is the contrast between the pairs; the cube of that
contrast changes sign under pair exchange and cannot
appear in a fully centred invariant rank-one orbit. Under
every order-four stabilizer possible for a length-six
orbit, each rational character in the standard rep occurs
at most once, so the orbit contributes at most one
centred colour term. More explicitly the subgroups are
a cyclic four-cycle (only alternating sign for a non-mean
character), a transitive Klein group (three nontrivial
characters, each simple), and an intransitive disjoint-pair
Klein group (one fixed standard contrast and two sign lines).
The standard-label cube invariant of S4 is one-dimensional:
on sum-zero coordinates it is generated by the sum of
the four cubes (or polarization). Thus no combination
containing an orbit of length six can supply the needed
three centre terms under a total budget of 13.

The only remaining profile under that budget is three
size-four orbits plus a singleton. For the mixed mean
pencil with L=3 the discriminant of a rank-one pencil
line is (λ−L)²[(λ+L)²−4], still nonsquare, forcing
a nonzero mean contribution per phase in each orbit.
Their three centred pair dyads must span all symmetric
colour forms, so normalize these to the three coinciding
slopes and the uniquely determined mean shifts above.
A singleton would again force binary residual rank≤1.
For finite distinct slopes use the symbolic Lagrange
remainder audit; under the last apolar relation the
only possible h lie in {−p−1,−p−3}. Substitution of
h=−p−1 violates the first minor by a factor 4(p+4)≠0;
at h=−p−3 the forced k=p+3 makes the orbit denominator
zero. Infinite slope reduces by colour swap to one zero
slope; two required apolar minor numerators have resultant
a nonzero scalar times p¹²(p+4)⁴. Exact symbolic certificates
B-E35-CROWN-ORBIT-RESIDUAL-RANK1-l4-pp.json and
B-E35-CROWN-ORBIT-RESIDUAL-RANK1-INFINITE-l4.json.
This rules out ≤13 in the equivariant class only.

### Larger physical overlap fixture

The l7,p1 conic reduces the two weighted tails in the 34³
overlap m2 chart from 24 to 23 products each. Exact compressed
rank 15,752 against same-mask local chart 16,448, 68 holes
per phase. Both verify 1,544,804,416 coefficients +3.
The exact rational macro-price dual lower is 15,918 in the
frozen four-category palette; see
B-E35-OVERLAP-CROWN-l7-p1-34cubed-MATCHED-CONTROL.json.
No ordinary frontier: the first 20 strongest ordinary
masked subbox replays are worse than their pinned references.

### Uniform equivariant bound for l≥8, p>0

The equivariant rank is at least 3l+2 for every integer l≥8,
p>0. In particular l=10,p=16 attains this bound by the exact
conic witness. Again this restricts the decomposition, not
unrestricted rank.

For each nonzero term attach to every label its tuple of the
two color coefficients in each of the three factors. Exact
row permutations have multinomial orbit size, divided only
by the stabilizer's action through rational factor signs.
Those signs have product +1, so at most four; they act
faithfully on the distinct row types. For one type the orbit
is fixed. For two types, unequal multiplicities give no
nontrivial sign quotient, hence orbit l (if one distinguished
name) or at least C(l,2). Equal multiplicities give at least
C(l,l/2)/2, larger than 3l+1 for l≥8. Three types give
multinomial at least l(l−1), divided by at most two (a
faithful elementary abelian sign group in S3). Four or more
types give at least l(l−1)(l−2)/4. Thus below 3l+2 the
only useful nontrivial orbit has length l and distinguishes
one name.

The centred binary G_λ requires three rank-one terms over Q,
by the same nonsquare discriminant. Each length-l orbit has
only one centred label profile per factor. The standard-label
invariant triple is one-dimensional (for l≥3 this follows
also by averaging the cube of the fixed-point-minus-one
character). Hence every such orbit has at most one centred
color term. Need three orbits, with at most one fixed
mean term remaining. The mean-pair pencil argument is
unchanged; the centred force and mixed slices span all
symmetric color dyads, so normalize these three orbits to
the interpolation chart.

For distinct finite slopes let h=s_1, k=s_2. Eliminate k
with the last apolar minor (its k coefficient is
−l(l−4)−p(l−3), nonzero). The other minors require either
h+ l+p−3=0 or
Q=h²+(3l+2p−6)h+2l²+3lp−8l+p²−6p+9=0.
The latter has discriminant l(l−4)=(l−2)²−4, never an
integer square for l≥5. At h=−l−p+3 the remaining factor is
l(l+p), not zero. Exact algebra in B-E35-CROWN-ORBIT-RESIDUAL-RANK1-ll-pp.json.

The infinite slope reduces by color swap to one slope zero.
For finite other slopes h,k with (h−1)(k−1)=λ+1, the
two nonzero-slope terms have mean shifts a=(l t+p)/(l+p),
b=t. Write w,e,f for weight and two mean shifts of the
zero-slope term; f=l/w. The residual's normalized B,C,D
coefficients (divide the pure mean polynomial by l) are
B=l p/(l+p)−w e²f, C=−w e f², D=−w f³. Hence
BD−C²=−w f³·l p/(l+p)≠0. If both zero and infinity slopes are present, the third
ray must u+v, of weight −1, with weights λ+1 for u and v.
The shifts are x+b y, b x+y and x+y, where b=l/(l+p).
Then H/l=−(λ+1)b³, J/l=−l b for the symmetric residual,
so H+3J<0 and H−J=l³p/(l+p)²>0. Thus the residual is
not rank one in this exceptional chart either.
