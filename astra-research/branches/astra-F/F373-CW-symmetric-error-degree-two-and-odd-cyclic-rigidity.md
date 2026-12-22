# F373 — Exact symmetric error degree two at leading order two for big CW

For canonical big CW of every width \(q\ge1\) over Q/R/C, at minimum count \(D=q+2\) and minimum Laurent pole (polynomial leading order) 2, the minimum normalized error degree of a **cyclically invariant aggregate** is 2. A rational-coefficient weighted-symmetric tape attains it. No linear aggregate \(T+tE\) with E cyclically invariant is possible in that leading-optimal class, even if the constituent tapes are allowed asymmetric rank-one factors. F363 attains error degree 1 only by breaking cyclic symmetry. This is stronger than the fixed-bilateral-unit impossibility of F361 on a different restriction; we do **not** insist on keeping either unit here, and do not claim a new ordinary or border rank.

### 1. Odd arity: near a symmetric invertible slice, cyclic min rank forces complete symmetry

General fact. Let R be a valued field with uniformizer t and residue characteristic not dividing the odd arity m, m≥3. A cyclically invariant order-m tensor over R, in \((R^D)^{\otimes m}\), with D-term split decomposition and a symmetric limit with an invertible contraction \(S(0)\) by the same covector e in all but two adjacent legs, is itself fully symmetric. Assume entries of the tensor regular, and the contracted matrix invertible at the limit. Cyclically shifting the contraction gives full D-basis factor arrays in every mode; every factor evaluates nonzero at e.

The D atoms as actual rank-one tensors are unique up to order. Indeed bundle all legs beyond two, giving three legs each with independent factor lists; in the two-leg slice space the only rank-one lines of a fully based diagonal span are the D native terms. Matching those lines yields the actual coefficients in the bundled leg and the atom itself. Normalize each constituent form at e to one, moving its coefficient into a weight \(\lambda_i\). Cyclic rotation is then a permutation \(\Pi\) of those unique weighted atoms, with \(\Pi^m=I\) and with weights constant along its cycles. If U is the first leg array and \(\Lambda=\operatorname{diag}\lambda\), the next leg array is \(U\Pi\) using an orientation for the permutation. Then the adjacent contracted matrix is \(S=U\Lambda\Pi^\top U^\top\), so
\[
 S S^{-\top}=U\Pi^{-2}U^{-1}.
\]
It has order dividing m but reduces to I because \(S(0)\) is symmetric. If \(H=SS^{-\top}-I\ne0\) had strictly positive valuation, the term mH in \((I+H)^m-I\) would have smaller valuation than all higher powers, a contradiction. Hence \(\Pi^2=I\), and \(\Pi^m=I\) with m odd forces \(\Pi=I\). Each atom uses the same normalized form in every leg. The statement also works archimedean for sufficiently close tensors, using separation of nontrivial mth roots of unity from 1. It is not a classification of arbitrary cyclic tensors with a nonsymmetric slice or of decompositions when rank exceeds D; the invertible limit and odd arity matter.

### 2. The symmetric first-error obstruction

Assume a cyclically invariant normalized aggregate \(T+tE\) at count D and pole ≤2. The unit contraction of \(T\) is the invertible symmetric Frobenius pairing, so §1 makes the generic normalized tensor symmetric with termwise symmetric atoms. Write it as
\[
 \sum_i \tau_i(t) (X_0+p_i(t)^\top X+\sigma_i(t)Z)^{\otimes3}.
\]
Each \(\tau_i\) is the 000 entry of the actual atom and has valuation ≥−2 by the tape bound. The factor matrix with rows \((1,p_i,\sigma_i)\) is invertible. No assumption of equal or fixed scaling between the input/output modes was made before §1.

Normalize the \(X_0\) slice by its inverse. The profiles \(p_i,\sigma_i\) are the eigenvalues on this common basis, have zero constant coefficient as their limiting slices are the nilpotent \(M_{x_j},M_z\), and are in \(tK[[t]]\). Moreover \(\sigma_i=t\sigma_0+O(t^2)\) with a single constant \(\sigma_0\): the relation \(x_1^2=z\) holds at the target, so evaluate its \(O(t)\) correction in the cyclic basis \(e,A_{x_1}e,\ldots,A_{x_q}e,A_ze\). All profile-dependent terms in that correction start at order \(t^2\), giving the same constant order-t term everywhere. This uses Laurent valuations, not a definiteness assumption on a real norm.

Put \(\eta_i=\sigma_i-t\sigma_0\), of order ≥2. Exact target coefficients give \(\sum_i\tau_i=O(t)\), \(\sum_i\tau_i\sigma_i=1+O(t)\). The coefficient of \(Z,Z,Z\) in the perturbed tensor is
\[
 \sum_i\tau_i\sigma_i^3
 = t^3\sigma_0^3\sum_i\tau_i
  +3t^2\sigma_0^2\sum_i\tau_i\eta_i
  +3t\sigma_0\sum_i\tau_i\eta_i^2+\sum_i\tau_i\eta_i^3
 =3t^2\sigma_0^2+O(t^3).
\]
Since the aggregate is linear and has zero target entry there, the whole coefficient must vanish, and hence \(\sigma_0=0\) in these fields. Then \(\sigma_i=O(t^2)\). Every coefficient with at least two Z legs is \(O(t^2)\) since \(\tau_i\) has at most a double pole; linearity says all these coefficients vanish identically. Thus \((\tau_i\sigma_i^2)_i\) annihilates the invertible evaluation matrix with columns \(1,p,\sigma\), forcing every \(\sigma_i=0\). This contradicts the \(X_0,X_0,Z\) target coefficient 1. The proof uses characteristic not three and leading pole two; it does not claim an error-degree lower at larger leading poles.

### 3. Matching symmetric rational tape

Start with the F363 affine circuit \(0,e_1,\ldots,e_q,\eta{\bf1}\), choosing \(b=(1-d^3)/q,\ \eta=2b-qb^2,\ d\in\mathbb Q\setminus\{0,\pm1\}\). Transform the points by \((I-b{\bf1}{\bf1}^\top)^{-1}\) and normalize weights \(\lambda\) by \(-1/\eta\); the moment is I and the affine relations hold. At the two nodes indexed 0 and \(*\), the weight ratio is \(\lambda_0/\lambda_*=-d^6\). Let \(r=d^2\), set \(g_0=G\), \(g_*=rG\), all other \(g_i=0\), and set \(G=[\lambda_*(r-r^3)]^{-1}\). Then \(\sum\lambda_i g_i=1\), \(\sum\lambda_i g_i^3=0\), and \(s_g=\sum\lambda_i g_i^2=\lambda_*G^2(r^2-r^3)\ne0\). Translate the common generator center to \(c=(\sum\lambda_i g_i^2 p_i)/s_g\). In the sum of D weighted cubes of
\[
              X_0+t(p_i-c)^\top X+t^2g_i Z
\]
all degrees 0 and 1 vanish, degree 2 is full canonical big CW, degree 5 vanishes by the centered squared-score moment, and degree 6 vanishes by the cubic moment. Degree 4 has the nonzero entry \(X_0,Z,Z\) equal to \(s_g\), so the tape is literally \(t^2T+t^3E_1+t^4E_2\) with exact degree 2 after normalization. All coefficients are rational; a scalar in a weighted cube can alternatively be placed in one factor if one insists on ordinary rank-one products over Q.

### Verification and prior

Run python3 f373-replay/verify_symmetric_CW_quadratic.py: 44,064 exact ordered coefficients for 48 rational symmetric tapes and 231 coefficients across 6 cosquare/permutation identities including cyclic arities 3, 5, 7 and 9. The impossibility is the moment/cosquare proof above, not inferred from search. [Landsberg–Michałek, arXiv:1601.08229, Example 4.17](https://arxiv.org/abs/1601.08229) already gives a symmetric big CW degeneration at count q+2 and relates border Comon; their displayed classical curve uses pole three and higher polynomial terms, not this optimal leading/error pair. [Ganesh–Koiran–Oliveira](https://arxiv.org/abs/2608.10179) supplies broad error-degree context; no absolute priority claimed. No publication.
