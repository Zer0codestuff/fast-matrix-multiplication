# F182: exact rational common-half search with two designated receiver deletions

**Scope.** This is an existence-and-witness algorithm for exactly three
homogeneous bilinear normalizations over Q, not a tensor-rank lower bound.
It permits arbitrary common-direction dimension and arbitrary conservation
kernel dimension. In cross-group use the three equations encode one pivot
rank decrease and two specified receiver rank decreases. The surrounding
incidence restrictions on receivers are still required. Four or more such
equations in dimension >2 are not covered.

## Statement and certificate

For rational s×d matrices P_0,P_1,P_2 and b∈Q³ nonzero, decide if some
x∈Q^d, y∈Q^s satisfy y^T P_i x=b_i and return an exact witness if so.
For fixed x, let A(x) contain rows (P_i x)^T. This is equivalent to asking
that b is in the image of A(x). Apply an invertible rational row change
sending b to e_0. Write the new rows as a(x),D_1(x),D_2(x), with D the
matrix of the latter two. Existence for this x is exactly rank([a;D]) >
rank(D), with one subsequent rational solve for y.

- If rank D=2 and the condition holds anywhere, a 3×3 minor is a nonzero
  homogeneous cubic. Dehomogenize on a coordinate chart; any nonzero
  homogeneous polynomial still is nonzero there. A polynomial of total
  degree ≤k in n variables is detected on the integer simplex
  Σu_i≤k, u_i≥0: expansion in the product binomial basis gives a
  unitriangular evaluation matrix. Try the degree-3 simplex in x_0=1.
  If rank D≤1 identically, the same observation with 2×2 augmented minors
  proves completeness for rank-one success.
- Solve D(x)=0 by kernel basis. At rank zero success is the linear condition
  a(x)≠0, so a basis vector suffices.
- Remains the rank-one success locus when rank D=2 generically and no
  rank-two branch succeeded. Then a=c_1 D_1+c_2 D_2 over Q(x).
  On any selected nonzero 2×2 minor Cramer's rule expresses c_1,c_2 with
  denominator dividing that minor. In Q[x] each reduced denominator
  divides every nonzero 2×2 minor, hence their gcd g. Thus if g(x)≠0 the
  relation still holds after substitution, even if all minors vanish at
  the particular x. It suffices to search factors of g, which is of
  degree ≤2. This is the step that excludes accidental higher-codimension
  rank-drop points without solving their polynomial system.
- A linear factor gives a rational subspace. All 2×2 minors of D vanish
  there, and any rank-one success is detected by the degree-2 simplex.
  If g has an irreducible quadratic factor q, q is a scalar multiple of
  a selected 2×2 determinant. Write B for its rational polar form with
  B(v,v)=2q(v). If rank B=2, orthogonal reduction identifies the nondegenerate
  binary quotient with an anisotropic quadratic form: a nonzero rational
  binary zero would split q. Hence the only rational zeros lie in the
  radical, where the subspace method again applies. Rank B=1 contradicts
  irreducibility. If rank B≥3, setting the two entries of a determinant
  row to zero gives a rational subspace of dimension ≥d−2 of zeros, too
  large to fit in the radical (dimension ≤d−3). A rational basis vector
  outside the radical supplies a nonsingular zero p. For v in a rational
  linear complement of Qp, q(v)p−B(p,v)v parametrizes a Zariski-dense open
  part of the projective quadric: every point with B(p,x)≠0 is obtained
  on its line through p. If there is a successful rank-one point then
  some augmented 2×2 minor is not identically zero on the irreducible
  quadric, and the degree-4 simplex detects it in this parametrization.
  Exact evaluation of the original equations rejects all spurious points.

For d≤2 the binary specializer F179 instead follows rational roots of a
nonzero augmented minor, or exact generic-rank probes, and checks the
projective point at infinity. That version permits any number of rows.

## Reproduction and limits

Run with the project FLINT-backed Python:
`SYMPY_GROUND_TYPES=flint ../../../.local/env/bin/python -B F182_three_normalizations_exact_quadric.py`.
Regression includes an irreducible determinantal conic, a four-variable
quadric, a linear exceptional locus missed by the generic grid, a
gcd-one negative isolated locus and 120 generated exact targets.
`F182_quadric_exact_independent_multi_receivers.py` reproduces the selected
r45 applications; existing F145/F163/F136/F156 chart counts are unchanged
under the selected search. Its search is complete in the direction
parameter and for feasibility with the specified three deletions and
recipient span mask, **not** optimized over all possible extra accidental
deletions on a feasible fiber, arbitrary other span contracts, split
strata, or nonlinear redistributions.
