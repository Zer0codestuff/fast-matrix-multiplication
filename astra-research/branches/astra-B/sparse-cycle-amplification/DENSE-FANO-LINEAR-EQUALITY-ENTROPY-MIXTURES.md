# Equality structure of linear selectors and exclusion of two affine charts

These are exact statements about the Fano bank's entropy objective,
not a new unrestricted lower bound. Labels are binary. The number
of role bits in §1 can be any r≥2; §2 is written for r=3.

## 1. Tight linear pencils have a physical support and a diagonal rank profile

Consider a linear selector on a d-dimensional physical T subspace
P⊂G. Write its linear output maps as M(a)=M(0)+sum_j a_j A_j,
where M(0):P→G is inclusion. A determinant of a fixed projection
onto P has degree ≤d and value 1 at role zero. Its multiplicity
at each role is at least d−rank M(a); the multiplicity
Schwartz–Zippel bound over the binary r-cube gives
```
        sum_{a≠0} rank M(a) ≥ (2^(r−1)−1)d.
```
Assume equality. Choose physical coordinates so the first d
rows of M(0) are I and all other rows are zero. Every d-minor
has the same forced total multiplicity ≥2^(r−1)d on the
*nonzero* cube points. Every minor using an external row also
vanishes at role zero; hence it is the zero polynomial.
The top d-minor is invertible over the rational function field.
Replacing any single top row by an external row gives
Cramer's rule, so every external row of the full affine pencil
is identically zero. Thus every directional output is already
in P; equality cannot use nonphysical direction spill.

The top determinant f has degree exactly d and all its
multiplicities at binary roles equal the corresponding nullities.
It factors completely as product of d affine linear terms
1+ell_j(a) with nonzero binary linear ell_j. To see this,
sum its multiplicities on all 2^r−1 hyperplanes avoiding zero:
each nonzero role lies on 2^(r−1) of them, so the mean exceeds
2^(r−2)d. The restriction to a selected hyperplane with
greater sum must be identically zero by multiplicity
Schwartz–Zippel in r−1 variables. Divide by the resulting
factor 1+ell; this subtracts one unit at each of its 2^(r−1)
points and preserves maximal total multiplicity and f(0)=1.
Iterate. Thus the role rank profile is always exactly that of
a diagonal selector with the multiset ell_j, even if a common
diagonalizing basis was not given. In addition at the
eigenvalue ell(a) the generic geometric multiplicity agrees
with its algebraic multiplicity m: apply Schwartz–Zippel to
each (d−m+1)-minor on ell=1. The forced total multiplicity is
2^(r−1)+(d−m)2^(r−2), strictly above its degree-bound
(d−m+1)2^(r−2). Homogenize via x=ell(a) to transfer this
statement to the rational function pencil sum_j a_j A_j.
No simultaneous constant diagonalization is claimed.

## 2. Arbitrary two-chart mixtures, including different affine dimensions

Let J∈{0,1} have arbitrary weights p,1−p. Conditional on J=j,
let T be uniform on an affine coset t_j+P_j, dim P_j=d_j, and
let the conditional selector be affine-linear in T and achieve
sum_a H(Z_a|J=j)=3d_j. The overall law need not be deterministic
given T on overlapping t charts. Then sum_a H(Z_a)≥3H(T).

Indeed the entropy difference equals
sum_a I(J;Z_a)−3I(J;T). By §1 each directional image lies in its
own P_j, so each role distribution in a chart is uniform on an
affine subspace with directions U_{a,j}⊂P_j.

If the two input cosets are disjoint, theta=t_0+t_1 lies
outside P_0+P_1. Project along P_0+P_1. For a role's two
output cosets to overlap, their projected offset difference
must vanish. This offset is affine linear in a with nonzero
role-zero value theta modulo P_0+P_1, so it vanishes on at most
four binary roles. At least three roles distinguish J
perfectly, and I(J;T)=H(J).

Otherwise write W=P_0∩P_1, m_j=d_j−dim W and λ_j=2^(−m_j).
The input intersection occupies fractions λ_j in the two charts.
For probabilities x,y let F(x,y)=(x+y)h_2(x/(x+y)) be homogeneous
binary entropy, with natural convention at zero. Thus
H(J|T)=F(p λ_0,(1−p)λ_1). Put
c_{a,j}=dim(U_{a,j}/(U_{a,j}∩W)). At each role the fraction
α_{a,j} of chart-j outputs belonging to both role supports
is at most 2^(−c_{a,j}); an empty intersection has α=0.
Apply the linear rank bound to the affine directional pencil
with output projected into P_j/W and rank m_j at role zero
(restrict the domain to any m_j-dimensional complement on
which the zero map is injective). This gives
sum_{a≠0} c_{a,j}≥3m_j, and 0≤c_{a,j}≤m_j.

For a fixed role the uncertain observations are precisely its
intersection, with contributions x=p α_{a,0} and
y=(1−p) α_{a,1}; posterior odds are constant there by
uniformity within each chart. Hence H(J|Z_a)=F(x,y). The function
F is increasing in both arguments. We need maximize
```
   sum_a F(p 2^(−c_{a,0}), (1−p) 2^(−c_{a,1}))
```
under just the two box+sum constraints above. For each chart j
we may reduce nonnegative c_{a,j} to get sum exactly 3m_j
without lowering the objective. Crucially F(p 2^(−c),y) is
**convex in c** for fixed y: using natural units and differentiating,
its second derivative is (ln 2)^2 x [ln(1+y/x)−y/(x+y)]≥0
(x=p 2^(−c)). The base change to entropy in bits is a positive
constant. The zero case follows by continuity. The analogous
convexity holds in chart 1. Thus holding the other allocation
fixed, the maximum occurs at an extreme point of the box with
fixed sum: for m_j>0 put three c's equal to m_j and four to 0.
This can be done in order for the two charts without lowering
the score; for m_j=0 the same pattern serves with all c zero.

Lastly F has nonnegative mixed derivative in x,y
(natural units: 1/(x+y)), so pairing the two lists with the
same order maximizes their summed F. Thus we can price at most
4F(p,1−p)+3F(p λ_0,(1−p)λ_1) = 4H(J)+3H(J|T).
This proves sum_a I(J;Z_a)≥3I(J;T) and the desired result,
without equal dimensions, equal role ranks, or equal priors.
More than two charts remain open in general.
