# Mixed coefficient growth gives a lower in an explicit product-perturbation model

Internal exact real ordered bilinear result. This treats an adversarial rounding **model**, not actual deterministic floating-point rounding; no assertion that IEEE relative errors can be set independently. Fix a simple selected mask with E width-w outputs and partition the decomposition into any discounted gates and counted helpers g. At each edge e let p_e count discounted own-block rank-one contributions and q_e=(w−p_e)_+. Let F_g be the literal output-support subgraph of helper g after ignoring e with a zero local input arm, and put σ_g=||Adj(F_g)||op, A=Σ_g σ_g. Define mixed shared growth at output e by

    J_e = Σ_g |c_ge| · ||a_g||₂ ||b_g||₂.

Then

    Σ_{e:q_e>0} q_e²/J_e ≤ A,           Σ_e J_e ≥ (Σ_e q_e)²/A.     (1)

In addition, for each output e there exist inputs all of whose physical entries are ±1 and perturbations of only the helper products by independently chosen relative errors in [−u,u], with exact linear stages, such that the absolute output error at e is at least

    (u/3) J_e.                                                 (2)

Thus (1) is an actual worst-case amplification **within the indicated independent-gate perturbation model**, in contrast to reading ℓ₁ coefficient growth as universally attained FP error. Settings e may use different adversarial inputs and perturbation signs. The theorem is not a simultaneous-alignment guarantee. It imposes no claim on a rounding realization with fixed machine arithmetic, coherent errors, mixed alternative basis operations, or arbitrary-depth algorithms outside the given paired representation.

## 1. Mixed support debit

The own diagonal identity gives `q_e≤Σ_g sqrt(h_eg)` by truncated nuclear rank charging, where `h_eg=|c_ge| ||a_{g,i}||₂ ||b_{g,j}||₂`. This is the same proof as in the global footprint theorem; all discounted ranks need only be bounded and all other coefficients may be arbitrary. For nonnegative weights z_e and fixed counted helper g, Cauchy gives

    Σ_e sqrt(z_e h_eg)
        ≤ sqrt[(Σ_e z_e |c_ge|) (Σ_{(i,j)∈F_g} ||a_{g,i}||₂ ||b_{g,j}||₂)]
        ≤ sqrt[σ_g (Σ_e z_e |c_ge|) ||a_g||₂ ||b_g||₂].

Unlike the earlier ℓ₁ proof this uses the actual adjacency spectral norm with ℓ₂ vectors of the physical vertex norms, no bound by products of ℓ₁ sums. Sum over g and Cauchy again. Then optimize z_e over active q_e using `(q_e/J_e)²` to obtain (1); all denominators on active coordinates are positive from the own-block argument.

If every helper has matched support, σ_g≤1, so A≤d. With one private product per output, d=o(E), and fixed w≥2, Q=E(w−1) and the harmonic mean of J is ≥E(w−1)²/d→∞. Thus the local cubic shared growth barrier has an independent-perturbation consequence even with exact matched coefficients and arbitrarily optimally rescaled input forms. More generally on a D-regular graph, σ≤D, so A≤dD; for d=O(E/D) and one private per output, a fixed fraction of outputs must have J_e=Ω(w²) at growing width. Ordinary separate dot products have J_e=w in the analogous full product perturbation model, so this is not just a comparison to a dense matrix format charged in a separate architecture. For helpers of unusually broad supports or many products the bound may be weaker. An all-helper representation has A perhaps large; no arbitrary-rank-only roundoff obstruction is asserted.

## 2. Attainment of a mixed-gain lower by some exact inputs

For independently uniform Rademacher inputs X,Y of the two physical arrays, any real fixed vector v obeys

    E|〈v,X〉| ≥ ||v||₂ / sqrt(3).

An elementary nonsharp proof: E U²=||v||² and E U⁴≤3||v||⁴ for U=〈v,X〉. Interpolating `E|U|² ≤ (E|U|)^(2/3) (E|U|⁴)^(1/3)` with Hölder yields the claim. Independent X and Y now give

    E Σ_g |c_ge| · |〈a_g,X〉〈b_g,Y〉| ≥ J_e/3.

There is some exact sign input pair attaining at least this expectation. For that pair, if helper g's computed product is multiplied by `1+δ_g`, choose δ_g∈{−u,u} with sign aligning `δ_g c_ge〈a_g,X〉〈b_g,Y〉` for **the given output e**; use either sign for a zero product. Other products and additions are exact in this model. The output error is then exactly u times the absolute sum at that input. This proves (2). Relative errors are on chosen products, not arbitrary additive changes to zero gates. The absence of alignment across output e is explicit; (1) gives a collection of separate worst-case outputs, not one perturbation vector forcing all of them simultaneously.

The comparison is compatible with ordinary normwise stable fast algorithms using different rounding models/solutions; see [Demmel–Dumitriu–Holtz](https://arxiv.org/abs/math/0612264). The fixed absolute coefficient growth used in other notes is from [Ballard et al.](https://doi.org/10.1137/15M1032168), applied differently here; [Dai–Lim](https://arxiv.org/abs/2207.08769) treats growth and error bounds in normwise analysis. No claim is made of an actual lower bound in those algorithms' full IEEE models, hardware timing, or literature priority. This report is retained locally.
