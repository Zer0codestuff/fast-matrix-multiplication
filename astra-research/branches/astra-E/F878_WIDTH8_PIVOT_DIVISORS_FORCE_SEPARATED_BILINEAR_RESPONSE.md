# F878. In the uniform width-eight threshold chart, all head-pivot factors attach to the same side

Private analytic strengthening of F877; not an exclusion. Continue its scope: full width-eight saturated arc, (P=2m), all 24 quadratic residue evaluations nine-wise independent. Fix primitive rank-one short residues (A_i^0=u_i\otimes v_i), with (v_i\in V^*). Vary the physical pivot by ((\alpha,\beta)\in P(U^*)\times P(V)) and write `α_i=α(u_i), β_i=v_i(β), ℓ_i=α_iβ_i`. Let (J_U,J_V) be the two constant determinant identifications taking α to a generator of its kernel and β to a generator of its annihilating covector line. The complementary cross arrays in F875 §4 are then linear in α and β respectively. Define the **unweighted** first-order response
[
  Q(\alpha,\beta)=
    [\epsilon^{-m}\mathcal B(\beta)F^{-1}\mathcal C(\alpha)]_0 .
]
This is a fixed 24×24 matrix of homogeneous bidegree-(1,1) polynomials, with (F) from the actual original arc, independent of the pivot. Its division by `ε^m` is coefficientwise integral by F875 and (F^{-1}=I+O(\epsilon^m)). Then there exist independent choices of side (row or column) for α and β, and one constant matrix (Q_*), such that
[
 Q_{ij}(\alpha,\beta)
     =(Q_*)_{ij}
      \begin{cases}\alpha_i&\alpha\text{ attaches to rows}\\\alpha_j&\alpha\text{ attaches to columns}\end{cases}
      \begin{cases}\beta_i&\beta\text{ attaches to rows}\\\beta_j&\beta\text{ attaches to columns.}\end{cases}
]
Every row and column of (Q_*) is nonzero and (Q_*) has rank eight. In particular no pivot-dependent mixing of weights among labels is possible at this residue level. The conclusion uses the actual homogeneous response and cannot be inferred merely from a different admissible pencil at each pivot.

## 1. Rational quadratic orthogonality identity

Choose physical pivot bases of determinant one with complementary vectors (J_U\alpha,J_V\beta), so the first coordinate of (A_i) is `ℓ_i(ε)=α A_i β`. The rank-one replacement error is (\det A_i /\ell_i(\epsilon)) times the complementary short rank-one coordinate; this is the literal 2×2 Schur complement. Normalize (A_i\) by its unit pivot and absorb the removed scalar into its own pole coefficient. On a safe pivot chart, the scalar units are therefore (\eta_i\ell_i), where (\eta_i=[\epsilon^{2m}s_i]_0) from the **original** factors. A quadratic evaluated on normalized short heads is (q(A_i^0)/\ell_i^2). Thus the fixed matrix in F876 is (R=\operatorname{diag}(\eta_i\ell_i)Q). Applying F877 equation (2) to this normalization, then canceling the invertible diagonal on the left, yields the rational identity
[
           Q(\alpha,\beta)\operatorname{diag}
                  \left(\frac{\eta_i q(A_i^0)}{\alpha_i\beta_i}\right)
                 Q(\alpha,\beta)=0
\]
for every original quadratic (q). No pole or residue is interpreted at an unsafe pivot until AFTER this identity of rational functions has been established on the dense safe open.

## 2. A ruling pole allocates a factor to one row or column

Fix a label i and the α-root `α_i=0`; view β as generic. By F877 the short heads lie on a smooth (1,3) or (3,1) curve. Its two projections have degrees 1 and 3, so at most three distinct labels share the same α-root (also if degree-three projection is inseparable). At that ruling choose (q) nonzero on i and zero on every other label sharing the root; this is possible by the nine-wise interpolation hypothesis. All other terms are regular there. Taking the simple residue of the identity shows
[
                  Q_{*i}|_{\alpha_i=0}\,Q_{i*}|_{\alpha_i=0}=0
]
as an ordinary outer product over the function field in β, with nonzero scalar factor omitted. Therefore either the whole i-th column or the whole i-th row is divisible by α_i as a homogeneous polynomial. This is a divisibility of every entry, not a single-point zero. The same proof allocates a factor β_i.

## 3. Population forces a global side for each ruler

On any generic safe pivot, the row and column spaces are weighted degree-seven evaluations at 24 distinct parameter positions, from F877; diagonal normalization of R to Q does not affect their support minima. Hence every nonzero row and column has at most seven zero entries. Moreover all rows/columns are nonzero by the same F877 argument.

For α assign each label a valid side as above. If row and column populations A and B are both nonempty, every entry in A×B with distinct α-roots vanishes identically, since it is of α-degree one but divisible by both distinct linear forms. For any row in A at most three indices in B share its root, giving `|B|≤7+3`; vice versa `|A|≤7+3`. This contradicts `|A|+|B|=24`. Therefore the assignment is uniform across all labels. In fact no label can have both sides valid, since changing just that assignment would give a mixed assignment. The identical argument gives global β attachment. Entrywise division by the two assigned factors leaves genuine constants, proving the claimed factorization. The safe generic rank is eight by F877 and survives these diagonal rescalings.

## Negative first-order control and open step

The modular scout `F878_M22_FIRST_ORDER_KOSZUL_CROSS_RESPONSE_SCOUT.py` intentionally relaxes the **global** consistency of different label pairs: it gives each pair independent variables for the effective 64 first-order error coefficients and four width-overlap jets. Its sampled native inverse-sandwich equations have rank30 in odd primes tested (3,7,101) and rank22 in F2. The induced individual physical cross response still spans all four independent bilinear entries, in every relative pair of residue heads. These finite-rank observations are NOT a proof about all projections or a realizable arc; they warn that a single-pair modular scout has not supplied a contradiction. Globally, the same native physical error must serve all labels and all pivots, and this is where the separated four-case response can be used next.

The abstract exceptional-curve control of F877 can be multiplied by these separated factors to satisfy the rational pivot identities. Thus the four factorizations by themselves do not rule out the exceptional chart. No assertion for larger poles or coalesced/nonuniform heads.
