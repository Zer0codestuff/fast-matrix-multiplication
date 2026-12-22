# A parity fixed point gives non-Gaussian actual RNE error in a seeded binary sum tree

Local B counterpart to natural left-to-right a4001315… and signed 36e693b3…. For **positive block-seeded pairwise accumulation** of independent uniformly distributed stored mantissas, the upper binary tree has an explicit non-Gaussian final error law. Exact ties do not become rare at its nodes: once child bins double regularly, a half-ulp tie is an arithmetic consequence of two even-grid counters with odd sum. Ties-even creates a parity feedback state and a limiting variance ( (\sqrt2-1)/2) in **root ulps**, not the independent continuous-uniform per-node value 1/6. This is actual deterministic p-bit RNE on the tree with exact base blocks, not pure pairwise starting from individual products and not a runtime improvement.

## 1. Stored-data model and controlled seeding

Take p significant bits, H=2^(p−1), w=b·2^L positive products P_l=X_lY_l/H² with all mantissas iid uniform [H,2H), b a power of two. At each of N=2^L base leaves, accumulate its b products exactly and round once at p bits. Combine the stored leaf results by a perfectly balanced binary tree of p-bit RNE additions only. Let (mu_H=E P_l), (j_0=\lfloor\log₂(mu_H b)\rfloor), and (Delta_0=2^{j_0}/H), (D_0=H²Delta_0=H 2^{j_0}). Let (Delta_k=2^kDelta_0) be the predicted ulp of level k. Assume N→∞ and
```
 H ≫ log w,       min(b,bH²/w²) ≫ log(w+H).
```
For example b comparable to a power of two near (log w)^2 and H≥cw satisfies these inequalities when H is polynomially bounded in w. The statement concerns an ideal normalized finite-exponent rounding model and may be implemented with exact integer base blocks; no claim that seeding costs fewer products.

Since b is dyadic and (mu_H→9/4), the mean μ_H b is in a binade with absolute margin γb for some fixed γ>0. Hoeffding ensures all exact seed block sums stay in that binade, with a fixed smaller positive margin, with failure ≤N exp(−c b). Their rounded stored values do likewise. Every node's sum of underlying stored leaves is a scaled version of an interval with that relative margin, and k levels of relative rounding change its value by a factor between ((1-C/H)^k) and ((1+C/H)^k), by positivity. H≫log w therefore keeps all pre-round and rounded node values within the predicted binades simultaneously on this event. There is no assumption of independent phase inside a possibly crossing binade.

For a seed, let (W_b=H²Σ_{l≤b}P_l) be its exact numerator. Its residue modulo (mathcal M=2^{L+2}D_0=Θ(Hw)) is close to uniform in total variation, by the single-product characteristic bound and independent lanes:
```
     TV(W_b mod 𝓜, uniform) ≤ C 𝓜 exp[−c min(b,b H⁴/𝓜²)].
```
Use one-coordinate gap and near-zero quadratic bound from 74328428… §2, which works for any modulus; nontrivial frequency ≥1/𝓜. The assumption makes the union/coupling error over N independent blocks decay faster than any power of w. Hence we may rigorously replace all seed residues by independent exact uniforms, and use the fixed-binade surrogate for the whole tree, with negligible error.

For a uniform W_b modulo 𝓜, the rounded integer counter (K_0=RN_{even}(W_b/D_0)) modulo (2^{L+2}) has mass (D_0+1) numerator residues per even counter and (D_0-1) per odd counter (D_0 even). Its odd probability (q_0=(D_0−1)/(2D_0)). **Conditional on parity, the higher bits are exactly uniform**. This uniformity even holds after additionally revealing the base-leaf normalized residual, by invariance under numerator shifts of 2D_0. The fused effect of all leaf rounding errors in root ulps is the average of N bounded, mean-zero, independent grid residuals, and tends to zero in L². The left-to-right bias coefficient in a4001315… is irrelevant to these exactly seeded leaves.

## 2. Parity and error recursion: deterministic ties-even induces a state transition

On the good fixed-binade event a parent's integer counter satisfies
```
          K′ = RN_even((K₁+K₂)/2),
```
since the parent grid is double each child grid. With rounded child parity bits β₁,β₂, write (K_i=β_i+2U_i). For the first L operations, enough seed bits were retained to evaluate low-digit residues and rounding (division by two consumes one bit; tie-even is translation equivariant by an even output multiple). Conditional on each child's lower transcript (all errors generated below it and its own parity), the higher bits U_i are uniform and independent between disjoint subtrees. Thus:
- If β₁=β₂, the sum is even and the addition is exactly rounded. The parent parity is a fair bit, because (U₁+U₂) modulo two is fair.
- If β₁≠β₂, the addition is exactly at a half step. Its normalized residual is ±1/2 with equal conditional probability from the next bit of the sum, but **the output parity is always even**.

In either case, after revealing the parent residual and parent parity the unused high bits of K′ are again uniform: after conditioning the low sum bit(s), the remaining part of (U₁+U₂) is uniform and rounding only applies a fixed affine shift. This proves induction, not a random-tie hypothesis. In particular with q_k=P(odd at level k),
```
    q_(k+1)= ½[q_k²+(1−q_k)²],     q_* = 1−1/√2,
    t_k := P(tie in add above level k) = 2 q_k(1−q_k) → √2−1.
```
The map enters a compact interval with derivative magnitude <1, so convergence is uniform for the seed q_0 here. Every individual tree error has conditional mean zero given completed lower-level transcripts/parities; within each level disjoint subtrees are independent. Errors from different levels are hence orthogonal in the centered surrogate model. This does not claim their **magnitudes** are independent: tie events depend on the parity state.

## 3. Root limit, variance, and rigorous non-Gaussian witness

An addition at depth k measured from the leaves contributes direct error ξ_k ∆_k, where ξ_k is 0 or ±1/2. All direct errors add linearly to the final error (rounding errors are additive corrections to those actual child values). There are 2^(L−k) nodes at level k. Dividing by (Delta_L^2), the variance of the upper tree is
```
      ¼ Σ_{r=0}^{L−1} 2^−r t_(L−r−1) → (√2−1)/2.
```
Independent continuous uniform error at each such node would give ((1/12)Σ_{r≥0}2^{-r}=1/6). The actual variance coefficient is larger by (3(\sqrt2−1)approx1.24264), because exact half steps persist. Mean zero follows from the tie signs' conditional fairness, not from assuming stochastic rounding.

For a distributional limit keep only the top h update levels; contributions beneath are orthogonal with normalized total variance O(2^−h). Their bottom parities converge for each fixed h to iid Bernoulli q_* as L grows, and the same finite transition tree governs the top block. Sending h→∞ gives a unique joint limit (E,β) of normalized root error and root parity. Orthogonality plus bounded martingale differences give uniform moments of every fixed order: reveal nodes from the bottom upward and bound their normalized jumps by 2^{k−L−1}, whose squared sum over all nodes is ≤1/2. Azuma gives a uniform sub-Gaussian tail in the ideal model, so fourth moments also converge. In actual paths generic relative rounding bounds bound normalized accumulated error by O(L+1), even on binade anomalies; the superpolynomial coupling failure times this factor is negligible for any fixed moment. This validates using the recursive law, not just first-order expectations.

An exact fourth-moment check shows the law is not Gaussian. Let p₀=1/√2, p₁=1−p₀, (V=E E²=p₀p₁), (A_i=E[E²1_{{β=i}}]). The fixed point has (A_1=(p₀ V)/(3+2p₀)): a new odd counter occurs only for equal child parities, has half probability there, and receives one quarter the child-error-square sum (mixed odd moments vanish by sign symmetry within each parity). Write (C=p₁ A_0+p₀ A_1). With two independent child states and normalized update (E′=(E_1+E_2)/2+ξ), expand the fourth power; conditioned on the child states ξ has mean and third moment zero, equals ±1/2 on different parities and 0 otherwise. One obtains
```
     M₄ = M₄/8 + 3V²/8 + 3C/4 + V/8,
     M₄/V² = (3V²+6C+V)/(7V²) ≈ 2.605  (not 3).
```
This is non-Gaussian for the opposite reason from the signed left-to-right Brownian mixture (which has excess-kurtosis): here finitely many top tree corrections dominate and their forced even parity is dynamically coupled. The p-bit input randomization affects only the seed coupling and does not randomize subsequent ties-even choices.

The prior [Hallman–Ipsen computational-tree analysis](https://arxiv.org/abs/2203.15928) and [Higham–Mary](https://doi.org/10.1137/18M1226312) provide context for probabilistic summation and generic error models; they are not used to assume independent node errors or a uniform per-node variance. The structural parity recursion and this concrete seeded binary input footprint are essential. I did not find a primary previous result for this fixed point/variance/kurtosis on the specified actual stored procedure. No hardware, exact-record or generic unseeded pairwise claim.

## 4. Tie-mode comparisons in the same seeded tree

This calculation explicitly depends on the tie rule. The same seed coupling applies if only **upper tree** rounding at exact half steps is changed, with all non-ties still nearest and the base rounding unchanged.
- Always choosing the upper neighbor at a tie (positive ties-away) makes the parent parity fair at every level above the seed. Indeed, conditioned on child parities, the next bit of the sum is uniform, and the prescribed upward half-step shifts its parity by one but does not collapse both values onto even. Thus after the first level t=1/2, and each level contributes expected +1/4 of a root ulp (the number of nodes times their ulp-to-root ratio is 1). The total expected bias is (+L/4+o(1)) root ulps. Always choosing the lower neighbor gives (−L/4+o(1)). Generic relative forward errors still vanish if H≫L; this is a specifically observable bias in final ulp units.
- An independent fair choice upward/downward at exact ties also leaves parent parity fair, but now the direct error is centered conditionally, giving root variance tending to (1/4) in root ulps². Thus the original deterministic ties-even feedback reduces actual variance relative to randomizing only half-step decisions on this tree, while both exceed the continuous-uniform per-node calculation 1/6.
- Deterministic ties-to-odd yields the complementary fixed parity, but the same tie rate and root variance as ties-to-even. More generally, if all nodes at any given level use the same odd-or-even tie target (allowed to vary by level), the parity magnitude obeys (|q_{k+1}-1/2|=t_k/2), so (t_{k+1}=1/2-t_k²/2) and remains asymptotically √2−1. This observation does not optimize heterogeneous tie rules within a level.

The centered coefficient is exact for the limiting parity recursion; finite simulations may include rare off-bin nodes and finite-level effects.

## 5. Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3 verify_block_seeded_pairwise_rne_parity.py`. It checks 5,456 exact low-digit transitions, propagates the parity/error law with exact integer weights at depths 1 through 7 (depth 7 variance 0.2056989 and kurtosis 2.59967), and replays 8,388,608 actual stored products on seeded trees. The p17,w16384 fixture had no binade/grid anomaly and measured variance 0.20785 across 384 trials versus analytic 0.20711. The smaller p15 fixture has 18 actual anomalies and visibly noisier variance. Simulation checks distributional direction only; the fixed point, variance and non-Gaussian limit come from the residue proof.
