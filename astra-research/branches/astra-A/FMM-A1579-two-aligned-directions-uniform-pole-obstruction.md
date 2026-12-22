# A1579 | Two aligned inner perturbations already rule out the completion, with every exterior parameter

Scope: A1463's hypothetical rank-14 completion U of the active 21-product core of the 6³ rank-153 algorithm. **If any two of a_A,a_B,a_C are respectively proportional to their L lines, rank(U)≥15.** This includes an arbitrary third inner vector and arbitrary δ. The result is exact rank in characteristic zero (the auxiliary pole argument is geometric for its projected tensors), not a 152-term algorithm or global lower bound.

## A pole test stronger than the finite pure-cube specialization

Let a_A=τ_A L_A and a_B=τ_B L_B. A1529 gives τ_Aτ_B≠0 if rank(U)≤14. If δ_B≠0, the λ=0 rank-drop pencil A1534 and A1572 already contradict this. Otherwise, A1534 requires for every s≠0 a rank≤13 tensor
```
D(s)= C + t(s) L_A L_B L_C + s L_A L_B a_C,
t(s)=−(τ_A+δ_A s)(τ_B+δ_C s)/s = κ/s+O(1), κ=−τ_Aτ_B≠0.
```
All three oriented A1534 pencils specialize to the same conic after reparameterization, so waiting for their mutual intersection away from the pole would not help.

Crucially use the **aligned A side as contraction axis**, not the variable C side. In each of the three rotations there is a fixed exact quadruple f,u,v,w with f,u,v killing L_A, w(L_A)=1, and C_f invertible. Therefore reference normalization is independent of both edits, and only the w-slice changes. The ternary commutator 8-minor F(s,t) has total degree at most two in the edit coefficients s,t: its matrix update is the commutator of a fixed linear combination of X,Y with the rank-one matrix E=L_B(t L_C+s a_C)^T C_f^{-1}, and has rank at most two over the function field. Multilinearity of a determinant implies the claimed degree, including mixed terms. Write F(0,t)=F0+t F1+t² F2. Near the pole,
```
F(s,t(s))/t(s)^2 = F2 + (s/κ) F1 + O(s²).
```
This holds for **every** a_C. The mixed s t term only begins at order s² after division. The A1553 balanced quartic-product test would require this octic arc to lie in the cone of balanced products.

## First-order obstruction at eight distinct projective lines

In each exact witness F2 is a nonzero product of eight distinct linear forms. For any balanced split G0 H0, its quartics are coprime. A balanced arc through this point necessarily has first derivative in G0·S4 + H0·S4 for one split. To see the curve-lifting subtlety, the projective product map is proper with finite fibers (unique factorization gives only finitely many partitions); the arc can lift after a finite ramified extension. Fix scalar gauges on the two limit factors. A fractional order below 1 changing them could not cancel in the product: G0·dH + H0·dG=0 would, by coprimality and degrees, be only the removed scalar-gauge change. Thus both factors admit their expansion to order 1 with no lower changes, and the derivative is in the stated sum. In particular it vanishes at every projective intersection of a line from G0 and a line from H0.

For a pair of line factors of F2, join them if F1 is nonzero at their projective intersection. A balanced split must place every adjacent pair on the same side. The exactly reconstructed graphs in the three rotations are connected (16,22,19 certified edges respectively), so none has a balanced split with an allowed derivative. The pole curve is impossible. Repeated lines would require care in this argument; none of the three F2 witnesses has a repeated line.

## Reproduction

- `fmm_a1578_pure_cube_pole_tangent_certificate.py`: exact symbolic 8-minors, factor lists, cross-intersection evaluations; output `FMM-A1578-pure-cube-pole-tangent-certificate-result.json`.
- `fmm_a1579_pure_cube_pole_tangent_replay.py`: independently replays the classification via exact numeric FLINT matrices. For the factorization it checks proportionality on the 45-point degree-eight triangular Newton grid after dehomogenizing, then independently verifies every edge and connectedness. Result `FMM-A1579-pure-cube-pole-tangent-independent-result.json`.

A direction with just one aligned perturbation changes the rank-one leading pole tensor; this proof does not yet exclude that case.
