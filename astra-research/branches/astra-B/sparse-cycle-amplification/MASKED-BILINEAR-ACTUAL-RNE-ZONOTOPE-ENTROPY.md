# Actual RNE: a logarithmic product overhead for uniform RMS stability

B local proof. Builds on audited digital torus and frozen grids in `MASKED-BILINEAR-ACTUAL-RNE-DIGITAL-TORUS.md` §§2–3, and phase interface of `MASKED-BILINEAR-ACTUAL-RNE-DEPENDENT-SCORE.md` §2. **Does not use the dependent-score covariance bound or its r<2E cutoff.** No publication.

## 1. Statement

Use the same fixed dyadic binary RNE bilinear-plus-linear pipeline, each operation rounded to p bits, fixed coefficients and topology as p→∞, and no FMA crossing a data-data product boundary or original-input taps in decoder. Independent standard Gaussian coordinates are first physically rounded and benchmarked against the exact product on those stored inputs. Let E requested outputs, w lane width, r paired products, γ=r/E≥1, and u=2^(−p). For a numerical universal c>0,
```
liminf_{p→∞} ( E||actual−exact(stored)||² / [u² E w] )^(1/2)
  ≥ c γ^(−2) 2^(−16γ/3) sqrt(Ew/r)
  = c γ^(−5/2) 2^(−16γ/3) sqrt(w).                          (1)
```
Here the E immediately before || denotes expectation (elsewhere E is output count). In a family of circuits with w→∞, a bounded normalized Gaussian RMS coefficient as p→∞ per fixed member forces
`r/E ≥ (3/32−o(1)) log₂ w`.
In particular Ω(E log w) paired products in this architecture, whereas some exact thin selected-output families have E+o(E) products. This is precision-first, with no bound on which p approaches the limiting risk, and not a universal IEEE lower allowing changing circuits, higher precision, FMA, or integer/bit computation.

## 2. Max-volume normalized basis and finite decoder information

Localize as in the previous proofs: actual stored-coordinate chart, exact wire binades (isolating identically-zero wires), frozen tied-even decoder grids, and encoder residue classes. For all r product polynomials q_t, their scaled grid spacings s_t>0 are fixed on the binade chart: s_t=2·2^floor(log₂|q_t|). Let d be the linear span dimension of the product polynomials, with E≤d≤r, s=r−d. In a fixed Euclidean inner product on this polynomial span choose a subset I of size d maximizing volume among bases of **normalized coefficient vectors q_t/s_t**. Deterministic tie rule suffices; on this chart it is constant. For original unnormalized basis, write q_j=Σ_{i∈I} λ_ji q_i. In normalized coordinates the dependency matrix has U_ji=λ_ji s_i/s_j. Every square minor of U has absolute value ≤1: move its chosen normalized nonbasis vectors into the selected basis slots, so the minor up to sign is the full change determinant, a ratio of d-volumes. This includes singular replacements (minor 0) and empty minors (value 1). The q_t/s_t are dyadic, and λ_ji rational.

As in the dependent-score phase derivation, let L be the base period compatible with every scaled product and decoder grid, and integer B clear denominators of λ. Use period BL for independent phases so that the dependent circle characters have integer coefficients Bλ. Conditionally on the macro variables, encoder residues, and independent wrapped rounded symbols K_i modulo BL, write their signed rounding corrections as Z_i=s_i V_i for independent V_i uniform on the unit-centered cube. For each dependent j, after subtracting known-period multiples of L, its scaled input for rounding in units s_j is
```
    g_j − Σ_i U_ji V_i ,
    g_j = (Σ_i λ_ji K_i + f_j − Σ_i λ_ji f_i)/s_j .
```
This uses the first-order pregate perturbations f_t from the phase argument, not an assertion that the physically perturbed products still satisfy the exact nominal linear relations. The even L/s_j makes any removed period translate ties correctly. Reveal the **unwrapped** vector M of rounded-to-even integer bins of g−UV. This gives the original dependent coarse symbols used by the frozen decoder mod L. The actual scaled dependent gate correction is s_j(M_j−g_j+(UV)_j), so the total scaled output error is exactly of the limiting form
```
      D V + lookup(M),    D=(C_I+C_J Λ) diag(s_i).
```
The lookup includes the decoder rounding discrepancy and macro-conditioned encoder contribution. C_eff=C_I+C_J Λ gives the exact masked tensor when used with just the d basis q_i. Treating dependent gate residuals as independent, or revealing the full exact UV, would not yield the present bound. No limit of conditional discrete laws is assumed: compute the limiting unconditional second moment by joint digital torus convergence on localized boxes; each product tie has Haar measure zero even if dependent phases meet along arithmetic strata, because each nonzero dependent q_j gives a nontrivial character. Decoder ties on discrete symbols are exact lookup events.

For each macro context and K, the number of possible M is at most
```
  vol_s(U[-1/2,1/2]^d + [-1,1]^s)
   = Σ_{k=0}^{min(d,s)} 2^(s−k) Σ_{|R|=|C|=k} |det U[R,C]|
   ≤ 2^(d+2s) .
```
For any realizable integer bin m, its closed unit cube lies inside the enlarged zonotope by the nearest-rounding bound; all interiors disjoint. The volume formula for a zonotope is sum of absolute full-dimensional generator determinants, applied to columns (U, 2I_s). It also follows by adding one generator at a time: extrusion along its direction adds its length times the (s−1)-volume of the orthogonal projection, and induction expands that projected volume into determinants. The crude last inequality follows by replacing 2^(s−k) with 2^s and summing all row/column subset pairs. For s=0 one symbol and volume 1. Uniformity in g and K is essential; g can carry arbitrarily large dyadic pregate shifts.

## 3. Projected signal has many large singular values

Set δ=1/(32γ). A physical gate among all r is poor if either |a_t(X)|<δ||a_t|| or |b_t(Y)|<δ||b_t||. The union probability per gate is ≤2δ from variance-one normal marginals, and needs no independence across gates. Expected number poor ≤E/16, so with probability ≥3/4 there are ≤E/4 poor **among all r**. That controls poor basis gates even for the macro-adaptive basis selected above. On this event project onto the complement of the effective decoder columns of poor basis gates, with dimension n≥3E/4. Denote the projected D by D_0. A non-poor i has s_i≥|q_i|≥δ²||a_i||||b_i||. For any orthogonal projection onto a k-dimensional subspace of the remaining n-space, the projected exact tensor has squared Frobenius energy w k (output slices w-orthogonal), injective norm ≤1, and its deficient basis factors vanish due to the choice of subspace. By testing this tensor against itself then Cauchy over d terms,
```
     ||P D_0||_F² ≥ δ⁴ (w k)²/d .
```
This works even if the intrinsic c_eff directions are huge or highly anisotropic, and for arbitrary k-subspaces (not just physical outputs). Let m=ceil(n/2). Apply the inequality on the trailing n−m+1 singular directions; their squared singulars sum ≤(n−m+1)σ_m², hence σ_m²≥δ⁴ w²·3E/(8d). Project onto the top m singular directions and identify with R^m, writing the resulting map F. Both projections depend on macro values but not on independent V or M.

## 4. Entropy cut and product-count consequence

For Y=F V, choose an m-column submatrix of F with |det|≥product of its singular values divided by sqrt(binomial(d,m)) (Cauchy–Binet). The selected cube coordinates have entropy zero before this square map; adding the other independent coordinate contributions does not decrease entropy, by conditioning on them. Therefore, for natural logarithms,
```
 h(Y) ≥ m log σ_m − (1/2) log binomial(d,m),
 h(Y|M) ≥ h(Y) − log #(M).
```
These are ordinary differential entropies for full-dimensional Y and a finite discrete label. The density of Y is bounded via the chosen square submatrix; supports are compact, and every positive-mass conditioning event still has bounded density up to its finite inverse probability. By the Gaussian entropy maximum at given mean square and Jensen, any deterministic conditional shift a(M) satisfies
```
 E||Y + a(M)||² ≥ m/(2πe) · exp(2 h(Y|M)/m).
```
This also follows by applying the isotropic Gaussian bound separately to each label, then averaging log energies. Use the actual decoder and pregate lookup for a(M); all conditioning is on a fixed macroscopic input and fixed independent coarse symbols so the uniform V premise is valid.

The two entropy costs total at most (d+2(d+2s)) log 2 ≤4r log 2 in the exponent numerator after doubling. Since m≥3E/8, the risk is at least m σ_m²/(2πe) × 2^(−32γ/3). Multiply by probability at least 3/4 for the good macro event and substitute δ. This gives (1) with e.g. c=(3/8) sqrt(3/(8πe)) / 32². Exact stored target's expected output energy tends to Ew. Freeze charts and pass from bounded localized second moments to the lower on the whole Gaussian space (monotone exhaust), not by independence at finite p or a uniform limit in dimension. Taking log₂ of (1) with bounded coefficient gives (16/3)γ+(5/2)log₂γ≥(1/2)log₂w−O(1). If γ exceeds a large multiple of log w the claim is automatic; otherwise log₂γ=O(log log w), giving the explicit 3/32.

## 5. Prior and failure probes

- [Shannon, *A Mathematical Theory of Communication*](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x), Part III, is prior for the Gaussian maximum-entropy argument, not the physical decoder information bound. [Shephard, *Combinatorial Properties of Associated Zonotopes*](https://doi.org/10.4153/CJM-1974-032-5) is prior for zonotope geometry. Scalar rounding and probabilistic FMM prior are separated in the base note.
- A bad unnormalized basis can have arbitrarily large normalized minors even for proportional products; controlling entries alone would *not* suffice for exponential O(r) joint bin cardinality since determinant can grow super-exponentially in dimension at square aspect. Fixed macro normalization and max-volume basis are indispensable in this proof.
- Another wrong shortcut: use the variance lower for independent q only, or count every dependent product as revealing a continuous real congruence, thereby losing all signals at s≥d. The actual decoder only needs finite bins, including in positive-probability ties. This argument allows arbitrarily many decoder linear operations of fixed topology, but NOT p-dependent coefficients or p-dependent topology, fused data-product operations, or rounded *nonlinear* decoder operations.
