# C954 — A nonlinear selector beating the linear bank density must use large doubling

**Structural obstruction (not a general ceiling).** For (G=mathbb F_2^L), (N=|G|), take arbitrary (h_t:mathbb F_2^d	o G) linear in the labels at each t, with graph entirely arbitrary in t. Set (S_lambda={t+h_t(lambda):tin G}) for nonzero (lambda), (K_lambda=|S_lambda+S_lambda|/|S_lambda|), and (a_d=2^{d-1}-1). Then
[
  left(prod_{lambda
e0}|S_lambda|ight)
  left(prod_{lambda
e0}K_lambdaight)^{12a_d}
   ge N^{a_d}.
]
Thus at fixed role dimension d, if every role bank has subpolynomial doubling, no nonlinear per-role construction in this class beats the linear simplex exponent in the main power of N. In particular at d=3 a gap (N^{-gamma}) below the support-product threshold (N^3) requires at least one role bank with doubling (K_lambdage N^{gamma/252}). This does **not** rule out high-doubling nonlinear banks; C953 only tested the full product ceiling at the two small label dimensions.

## 1. Simultaneous affine quotient by the coset constraints

Assume (S_lambda) lies in at most (c_lambda) cosets of a fixed subspace (U_lambdale G). In the tuple-variable space (G^{d+1}) let
[
mathcal L(t,z_1,ldots,z_d)=
       (t+sum_i lambda_i z_imod U_lambda)_{lambda
e0}.
]
The constraints of membership in any chosen allowed tuple of cosets define an affine fiber of a *single* linear map (mathcal L). Its t-projection, if nonempty, is a coset of the same subspace (V=operatorname{pr}_tker mathcal L), independent of the chosen tuple. Because every t admits a selector, these cosets cover G. In particular
[
      dim Vge L-sum_{lambda
e0}log_2 c_lambda .
]
This argument does not assert that the original nonlinear selector is affine on any of the cosets or that original (S_lambda)'s include whole cosets.

Choose a linear section (tmapsto(t,z_1(t),ldots,z_d(t))) of (operatorname{pr}_t:kermathcal L	o V). Compose every output (t+sum_ilambda_i z_i(t)) with one fixed linear retraction (P:G	o V) fixing V. This results in the square matrix pencil (M_lambda=I_V+sum_ilambda_i Pz_i) with image dimension at most (dim U_lambda) for each nonzero role. In particular (M_0=I_V).

## 2. Linear determinant barrier

For (D=dim V), the nonzero polynomial (det M_lambda) has total degree at most D. Its multiplicity at a point is at least the nullity of the evaluated matrix: with invertible constant row/column changes, every now-zero row supplies a factor of order at least 1 in all determinant terms. The multiplicity Schwartz–Zippel bound sums multiplicities over (mathbb F_2^d) to at most (D,2^{d-1}); 0 has multiplicity 0. Consequently (sum_{lambda
e0}operatorname{rk}M_lambdage a_dD). This is B's linear-pencil bound in DENSE-EXPURGATED-SELECTOR-AND-MULTIPLICITY-CEILING.md, now applied on the common quotient-section subspace V. We obtain the coset-budget inequality
[
 sum_{lambda
e0}dim U_lambda ge a_dleft(L-sum_{lambda
e0}log_2 c_lambdaight).
]
The formula holds even if the right-hand side is negative, but that regime proves nothing.

## 3. Doubling theorem and exact removal of constant factors

Use [Gowers–Green–Manners–Tao, *On a conjecture of Marton*](https://arxiv.org/abs/2311.05762): with doubling (K_lambda), (S_lambda) is covered by at most (2K_lambda^{12}) cosets of a subgroup of cardinality at most (|S_lambda|). Use the stated established exponent 12; any improved valid exponent can be substituted. The coset-budget inequality gives
[
  sum_lambdalog_2 |S_lambda|
       +12a_dsum_lambdalog_2 K_lambda
       ge a_dL-a_d(2^d-1).
]
Now take Cartesian powers G^H with the **same** label space and the coordinatewise copied selector. Each role set becomes exactly (S_lambda^H), its doubling becomes (K_lambda^H), and L multiplies by H; the additive error depends only on the number of roles and stays unchanged. Divide by H and let H tend to infinity. This proves the claimed exact inequality including when all doubling factors equal 1.

Over fixed odd characteristic p, replace the multiplicity sum by (Dp^{d-1}), (a_d) by (p^d-1-p^{d-1}), and use the suitable polynomial covering exponent for bounded torsion in [Gowers–Green–Manners–Tao, *Marton's conjecture in abelian groups with bounded torsion*](https://arxiv.org/abs/2404.02244). The same proof gives a scope-separated statement; we do not optimize the p-dependent constant or claim a computational implementation of the covers.
