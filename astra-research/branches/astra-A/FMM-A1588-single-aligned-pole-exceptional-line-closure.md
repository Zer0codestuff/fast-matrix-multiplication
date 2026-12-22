# A1588 | The local exceptional line at the double alignment closes for zero connecting δ

Scope: A1463's necessary rank-14 completion U of the active 21-product core of the 6³ rank-153 algorithm. Use the single-aligned chart a_A=τL_A, τ≠0, and δ_B=0. For every cyclic rotation:
- In a Zariski neighborhood of [L_B] in the projective space of a_B directions, the only directions that pass the two leading balanced-octic tests are on a single explicitly certified projective line through [L_B].
- **Every finite point of that line is in fact excluded by the first-order pole equation, for all a_C, δ_A,δ_C.** Thus no completion in this neighborhood, not just at the doubly aligned point. This does not treat the line's infinity, other components of the leading exceptional locus, δ_B≠0, or arbitrary completions.

## The scheme-local leading tests

At δ_B=0 the A1583 leading octic can be tested using either of the two axes whose factor in the pole tensor L_A a_B L_C is fixed L. In either case f,u,v kill L on the held axis, so f-reference is unaffected by the pole. The regular O(s) change of reference for the held C choice is reflected only in subsequent orders. At a_B=L_B, both leading octics have eight distinct linear factors (A1578/A1579).

Use incidence with the two sets of projective quartic factors and project to [a_B]. This map is proper on the open of both octics nonzero and has finite fibers there. At each of the 35² lifts of [L_B], factor pairs in each test are coprime. Therefore the differential in factor coordinates alone is injective (cancel the projective scaling), and the tangent dimension of the incidence is bounded by the dimension of admissible changes of a_B. A1582 builds the degree-8 tangent ideal exactly as the evaluation span of G·S4 + H·S4 at the 45-point triangle (an invertible evaluation grid). Its dimension is 29 for coprime quartics; the rank is also 29 mod 1009 in all samples, so combined tangent deficits certified by full-rank augmented systems transfer to characteristic zero. All but 25/75/25 partition pairs have tangent dimension 0. For each of the other pairs the tangent dimension is at most 1.

A1584 factors the leading octics **over Q(k)** on the exact affine line b=L_B+k d_B, identifying each polynomial factor at k=0 with a subset of the eight factors. With zero-based physical coordinates, the three tangent directions d are
```
0: (0,1,-1,-1,0,0,0,1,0)
1: (0,0,-1,1,1,1,0,0,0)
2: (-1,1,0,0,1,0,1,0,0).
```
The balanced pairs that factor along the line are **exactly** the rank-7 tangent systems left from A1582. This gives an actual line lifting through every remaining partition pair, not just a tangent vector. At each such preimage local dimension is ≥1 and embedding dimension ≤1, so it is a smooth one-dimensional local component, and the known lifted line is its full germ. The zero-dimensional cases are isolated points. The proper projection then shows there are no other components of the two-test locus meeting [L_B]; remove their closed images to obtain the asserted Zariski neighborhood.

## Uniform first-order obstruction on the finite line

The pencil A1534 at zero δ_B reads
```
D(s) = C − τ L_A b L_C/s − L_A(δ_A b + τδ_C L_B)L_C + s L_A L_B(a_C−δ_Aδ_C L_C).
```
Absorb the two constant terms supported on L_A ⊗ span(b,L_B) ⊗ L_C into the rank-one pole numerator. These move b along its line (and allow an overall scaling). In every held-axis witness, the leading octic along that line has five or six **fixed distinct linear factors**, independently of k. Thus at any intersection of these fixed lines, the derivative arising from the motion along the line is zero. This uses the fixed factor identity itself and remains true even at k where the other factor splits further.

In the regular tensor C+ε L_A L_B(a_C−δ_Aδ_C L_C), let F_j(ε,b) be the coefficients of the 8-minor under the pole update t L_A b L_C. The pole perturbation has rank at most two at all ε, since only w sees it and its normalizing reference remains unchanged **by the pole**. Consequently the remaining first-order coefficient after multiplying by s² is
```
−τ F₁(0,b) + τ² ∂ε F₂(0,b).
```
The ∂ε computation includes the change of normalization by the regular perturbation in the held C test: d(S N⁻¹)=(dS−(S N⁻¹)dN)N⁻¹, and similarly for the pole matrix. Discarding that reference change would not be justified.

At every reported edge from A1586 the two fixed linear forms meet at an exact rational projective point where F₁(0,b) is a nonzero constant in k and all nine components of ∂ε F₂(0,b) vanish identically in k. Verification uses exact determinants and their derivatives at k=0,±1, sufficient since F₁ is linear in b and the regular derivative of F₂ quadratic in b. Thus the pole's first derivative must be nonzero at every reported edge, regardless of the free third vector. The reported fixed-line graphs are connected and have ≥5 lines in all six tests. For each varying axis at least one held-axis octic is squarefree at **every finite k**: A1587 restricts to binary lines and reports gcd 1 of the degree-8 leading coefficients times discriminants. A squarefree binary restriction of full degree entails that the homogeneous octic has no repeated factor. Use the axis with gcd 1 for that varying direction.

By the proper lifting and coprimality argument of A1579, any balanced arc at that squarefree octic must have the derivative vanish at every cross-factor intersection. Hence each certified edge forces both fixed lines into the same quartic. Connectedness forces ≥5 lines into one quartic, impossible. The argument works when the non-fixed factor splits as well; only the squarefree property, fixed lines, and the edges are needed.

Artifacts: `FMM-A1582-single-aligned-full-balanced-tangent-result.json`, `FMM-A1584-pole-leading-local-exceptional-line-result.json`, `FMM-A1586-pole-line-fixed-intersection-certificate-result.json`, `FMM-A1587-pole-line-squarefree-cover-result.json` and paired local scripts. No rank-152 witness.
