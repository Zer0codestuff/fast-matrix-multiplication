# D810 — Already at 4×4 over C, 49 products can beat every raw Strassen recursion on every Schatten power proxy

Take the balanced rank-seven Strassen formula in trace order, with the D809 metric (S=(1,1/2;1/2,1)). Work over complex coefficients. The exact balanced rank-49 square is **not a local minimum** on the exact rank-49 Brent variety, for any of the positive objectives
`Φ_(p,κ)=Σ_atom (||A||_{S_p}||B||_{S_p}||C||_{S_p})^κ`, (1≤p≤∞, κ>0).
Here Γ is p=2,κ=1; Φ is p=κ=2. This does not contradict D796’s real second variation. Tensor repetition gives a smaller asymptotic coefficient-proxy base than any ordinary complex rank-seven raw-leaf recursion, without fewer arithmetic products.

## Construction and compatibility

With (X=(0,1;1,0)), (E=(I-X)/2) is a Hermitian projector in S, and (A_i E=0) on the base labels J={1,4} in zero-based M1…M7 order. These B_i are rank one, with (|E B_i|_S²/|B_i|_S²=1/4). On the two-digit physical A/B shared space put (E_1=E⊗I, E_2=I⊗E). For any unit complex (zeta), let (alpha=zeta-1, G=I+alpha E_2, H=I+\baralpha E_1). These are unitary in S⊗S; apply the physical A/B gauge G when first label i∈J, or H when second label j∈J in two separate formulas. Each preserves the entire tensor because a conditioned single-digit fiber is complete. At a simultaneous label (i,j∈J) both leave A invariant individually, so the inclusion–exclusion new tensor uses ((A,(G+H-I)B,C)) there and each single modification only on exclusive cells. It is the sum of two exact gauged formulas minus the original and therefore exact. All 49 products remain nonzero near ζ=1.

## Gram identity and Frobenius values

For a fixed intersection term form B'=(I+α E_2+conj(α) E_1)B. Since |1+α|²=1, each single projector’s self terms cancel, giving
\[
B'^\dagger B' = B^\dagger B + 2\mathrm{Re}(\alpha^2) B^\dagger E_1E_2 B.
\]
At the four intersections the column factor is rank one and each one-digit relative projector squared mass is 1/4, so the last matrix is (1/16) B†B. Thus each intersection singular value scales by (\sqrt\rho) where
\[
\rho=1+\mathrm{Re}(\alpha^2)/8 = 1-c(1-c)/4,\qquad c=\mathrm{Re}(\zeta).
\]
For (0<c<1) every positive Schatten-power objective strictly decreases simultaneously, and the other 45 contributions are unchanged. The optimum (\rho=15/16) in the two opposite-phase family occurs at c=1/2. For the Gaussian-rational phase (3/5+(4/5)i), (\rho=47/50) and Φ₂,₂ drops from (40000/81) to (2991808/6075), a relative (128/46875). Exact ordinary Gaussian-rational physical factors (use P=(1,1/2;0,13/15) for both digits after the rational pullback) reach (85651372170092075872570657973/173919273515915765760000000≈492.4777480873), below the balanced benchmark (≈493.82716049).

The general [Xie et al.](https://arxiv.org/html/2609.26077v1#S3.SS2) Frobenius base results over R and product-structured calculations are prior, not contradicted. For the complex comparison here use the de Groote classification plus the elementary balanced base proof in D786/D794, then multiplicativity of each leaf norm and induction even with different seeds in different branches (D809 §3). It also beats all D794 sandwiches of the fixed balanced square. It is not a rank or arithmetic bound, or a priority assertion about stability for unrestricted complex algorithms.

## Replay

`verify_D810_rank49_complex_exact_all_Schatten_descent.py` exactly checks all 4,096 complex Brent equations, 49 active terms, the four full weighted Gram identities, and the ordinary Gaussian-rational gauge witness. `verify-D810-rank49-complex-exact-all-Schatten-descent.json` contains both exact values and raw hashes. Pullback archive `4x4x4_m49_Qi_D810-equilateral-pullback.json.gz` raw SHA `a8666a87305b2998ff8287825ec392e73e67abd46d159ca2f210311273ef0544`; physical Gaussian-rational archive `4x4x4_m49_Qi_D810-plain-Schatten.json.gz` raw SHA `555d6b6aa9027bd2198dcdc4bf93f3b4fb1c283bdc48cb40882414eda1a8ff0e`. Saved locally; no publication.
