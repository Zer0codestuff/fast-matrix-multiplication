# Native binary minimal border rank is NP-complete already at coefficient order two

For every fixed integer h≥2, deciding whether a concise binary n×n×n trilinear tensor has a native F2 polynomial approximation of width n and first coefficient order at most h is NP-complete. This holds already for tensors with an identity slice and all remaining slices in one square-zero corner. Negative instances have geometric border rank >n even after algebraic closure. Positive instances have minimum order **exactly 2** at width n using the fixed padded constructions below. This closes the missing h=2 case of David Ganz [2612.04058v1, Question 11.5](https://hexagonmath.org/pdf/2612.04058v1) about the binary bounded-order problem. The order-one binary cubic decision problem itself is not claimed. Approximation order here is the first nonzero scalar parameter degree, not the error degree. No ordinary square product count is involved.

## 1. Four binary tag corners give a witness-independent relation

From 3SAT construct homogeneous Boolean quadrics. Include the homogenizing x0, variables x_i and clause auxiliaries y_j, impose z²=x0 z on each other coordinate, impose x0 y_j=L1L2 and y_j L3=0 for each clause where L is the affine unsatisfied-literal form. Over any characteristic-two extension, x0=0 forces zero, and otherwise x0=1 makes all other coordinates genuine binary bits, so feasibility is precisely satisfiability. No no-instance gains a point over the algebraic closure.

Adjoin two Boolean tags a,b, setting a²=x0 a and b²=x0 b. Let A be the linear space of symmetric matrices whose entries satisfy the linear versions of all these homogeneous quadrics (interpret each quadratic form by its pairing with the upper-triangular entries, without dividing by two). A rank-one symmetric matrix over any field is a nonzero scalar multiple of zz^T; a rank-one point of A is thus precisely a projective zero of the system, with both tags included. Its rank-one scheme is empty in a no-instance even geometrically. Let
```
π : A → F2^3,     X ↦ (X_00, X_0a, X_0b),       K0=ker π.
```
The three coordinates are free linear coordinates on A **on every input**, not just satisfiable ones. The old equations contain no tags; the two new equations simply identify X_aa=X_0a and X_bb=X_0b, leaving those coordinates free. On the old Boolean block, use the following occurrence normalization to ensure X_00 is free even in trivially unsatisfiable instances.

For the normalization, introduce **three fresh occurrence bits for every clause**, one for each literal. Force equality to the corresponding original variable by a homogeneous quadratic x0(w−x_i)=0. Introduce the clause auxiliary y as above but use its three independent occurrence bits w1,w2,w3 in its literal forms. The first clause equation contains the unique coordinate X_(w1,w2) with coefficient 1; the second contains the unique coordinate X_(y,w3) with coefficient 1. No other fixed equation uses either pivot. Set X_00 arbitrarily, satisfy the equality and Boolean equations by choosing coordinate pairs zero, then solve the two clause pivots independently. Thus π is onto, and one can select three fixed (computable) quotient slices H0,H1,H2 for every input. This step is purely linear in matrix coordinates; it does not assert a rank-one point with x0≠0 in a no-instance.

For any witness x with x0=1, use all four rank-one matrices
```
S_uv = (x,u,v)(x,u,v)^T,   u,v∈F2.
```
Their quotients (1,u,v) span dimension three. Their sum cancels the entire x-bank and every linear or squared-tag entry. The **only** surviving entries are the two offdiagonal tag-tag entries: Σ_uv S_uv = D=E_ab+E_ba. This matrix belongs to K0, is nonzero, and does not depend on x. In particular it lies in K0 even on no-instances. The four matrices are distinct; no quotient alone is asked to encode a complete Boolean certificate.

Let C_1,...,C_s be a basis of K0 with Σ C_j=D. It always exists over F2: begin with D and complete to D,e2,...,es, then replace the first basis vector by D+Σ_{j≥2}e_j. This invertible, deterministic basis motion sends a **single** nonzero direction to full support. It is not a map attempting to give all binary Boolean witnesses all-nonzero coordinates in a basis. That impossible one-point requirement is precisely what this four-lift argument avoids.

## 2. One constant hyperplane lift at each input, with exact circuit dimension

Use [Ganz Lemma 5.6](https://hexagonmath.org/pdf/2612.04058v1) with A and its distinguished subspace K0, adopting the integer incidence matrices of Lemmas 5.3 and 5.5 reduced modulo 2. Factor each C_j as C_j times the identity; this is deterministic and polynomial in the input. Denote the b0 fixed private rank-one lifts by B_jf. They are independent, their span meets the unaugmented original corner exactly in K0, and Σ_f B_jf=C_j because the signed incidence relation has signs ±1, all one in F2. These facts hold after arbitrary scalar extension. The rank-one scheme of W=A+span{B_jf} is the disjoint union of the original rank-one scheme and the b0 simple private points. The resulting W has basis the b0 private slots and the three original quotient lifts H0,H1,H2 and dimension b0+3, independent of feasibility.

A Boolean witness now gives n=b0+4 rank-one matrices: the b0 private matrices and the four S_uv. They span W because their quotients span all three extra coordinates. They sum to zero over F2 since Σ_j C_j=D=Σ_uv S_uv. The dimension forces this to be the **unique relation**, with all coefficients one, hence an exact circuit. Apply Ganz Prop. 3.2 at its minimal cubic format: the square-zero lift (I_n) plus the basis of W in an off-diagonal corner has an **actual native F2 polynomial tape** of width n and first coefficient order at most two. The incidence width may be made a sufficiently large polynomial in the old physical widths; then the sum of the two concise dimensions of W is strictly less than n, as in Ganz Remark 5.7. Thus [the first-order exact-circuit criterion](first-order.md) rules out order one on these cubic yes instances; exact width n is also impossible because rank-one matrices in the identity-plus-nil slice space cannot have a nonzero identity coefficient. Padding both corners only affects the physical supports, not the flattening lower bound or the rank-one scheme.

If there is no Boolean witness, the n-ray projected circuit cannot specialize to only b0 simple geometric points: use Ganz Thm. 3.4 and Prop. 4.3, or Lemma 4.2 (a collision at a simple rank-one point would yield a nonzero tangent direction). This rules out even geometric border rank n. Hence the same reduction works at all fixed h≥2 and is unaffected by possible higher-order native approximation.

Certificate membership in NP for fixed h: list the degree ≤h coefficients of all three factors for n slots, and compare the homogeneous tensor coefficients up to h using exact binary arithmetic. Certificates at lower first order fit the same representation. Integral encoding can use literal 0/1 input entries; the assertion for h=2 is specifically about F2, not a simultaneous all-ring tape. 
   
## 3. Prior art, falsification and exact replay

[David Ganz, Dec. 18 primary](https://hexagonmath.org/2612.04058v1) leaves the binary bounded-order case in Question 11.5 because its exact-circuit Proposition 6.3 is based on one extra full-support point. Its §10.5 uses a fixed distinguished hyperplane and **two** original rays to lower the degree of defining equations in characteristic zero; that construction does not give the present binary four-ray relation or solve F2 at order two. The geometric negative part is Ganz’s collision lemma. His subsequent [Dec. 21 paper on smooth cubics](https://hexagonmath.org/pdf/2612.05202v1) treats a geometric border-rank gap, not fixed native approximation order. This is a fixed-order complexity advance, not a numerical rank or exponent improvement.

The exact finite replay attacks the fragile steps directly: independent linear quotient surjectivity on repeated-variable and contradictory input fixtures after occurrence splitting; all four rank-one equations and their literal sum; basis full support over F2; exact small-model ordered coefficient tapes for padded binary circuits. The latter tests the algebra underlying Prop. 3.2 at the literal coefficient level; the primary lift lemma supplies the infinite family.

```
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify_binary.py | cmp - binary.json
```
