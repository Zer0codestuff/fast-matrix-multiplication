# The exceptional odd-phase RNE word forgets the Gaussian exact macro

The preceding complete phase diagram displays a nondegenerate ternary reported word at an exactly symmetric odd phase, even when the exact macro is concentrated at the central word. At the **fluctuation scale** the surprising statement is stronger: the reported degree of freedom becomes independent of the exact Gaussian macro. For the simplest literal stored iid three-word leaf law, the correlation is exactly (4/(3√2))^j after j balanced levels, even though no rounding is randomized and the reported word still has variance 2/3 local-ulps squared.

## 1. Decorated symmetric block theorem

Use the odd-centered count chart Q of the phase diagram (ordinary physical RNE, midpoints to the odd centered word only because the origin's stored count was odd). Start with independent copies of (X,G), with (X,G) jointly sign-symmetric, X integer, finite fourth moment, nontrivial marginal X, and G centered of variance σ²>0 with an exponential moment in a neighborhood of zero. X and G may be arbitrarily correlated within a block. For N=2^j run the literal Q tree on the X's, getting K_j, and define the exact fluctuation macro G_N = N^−1/2 Σ_i G_i. Then

    (K_j,G_N) ⇒ Uniform{-1,0,1} ⊗ Normal(0,σ²).

With actual exactly symmetric single-flat-binade input families this applies uniformly after the critical stage under the boundedness conditions specified below. It does not assert independence for an arbitrary approaching odd mean with unknown finite-H symmetry breaking.

The idea is to real-tilt the decorated macro and then control the small induced change of the integer tape law. This avoids imposing an unfounded independence between rounding errors and child means. Let P_τ be the marginal law of X under likelihood e^{τ G}/E e^{τ G}. With d(x)=(|x|−1)_+, its weighted variation satisfies

    Σ_x (1+d(x)^2)|P_τ(x)−P_0(x)|=O(|τ|)

by Cauchy, the X fourth moment, and the G exponential moment. Use real τ so this is a probability law and the usual monotone/variance bounds remain valid. Over any fixed number of Q steps the weighted difference is bounded by a fixed multiple of its starting size: the pushforward of a difference of two tensor products obeys d(Q)^2≤C(1+d(x)^2+d(y)^2), and the accompanying law has bounded second moment at those steps.

## 2. Local Lipschitz radius below √2

By the symmetric phase theorem the reference eventually has center mass close to 1/3, near-zero sign contrast, and arbitrarily small tail second moment. For the last property, the symmetric proof enters the W1 ternary basin, and the squared-distance estimate E d²(X_next)≤(8/9+4p)E d²(X) with Σp bounded gives eventual geometric decay. Advance this reference by a fixed number of levels to a sufficiently small neighborhood. Perturbed laws of small τ are in the same neighborhood at that time. The neighborhood is described by |z|,|D|,E d² small, where z=P(0)−1/3 and D=P([1,∞))−P((−∞,−1]).

For two nearby laws P,Q and their difference Δ, measure tail difference B=Σ_x d(x)^2 |Δ(x)| and central coordinates δz,δD. The exact signed recursion of one step is Q_*(Δ⊗(P+Q)). The same one-/two-outsider estimates as the crossover proof give

    B' ≤ (8/9+Cv) B + Cv (|δz|+|δD|),       v=max(E_P d²,E_Q d²).

Indeed each singleton outsider paired with a central label loses the factor 4/9 in squared distance, giving 8/9 after the two-mass companion; two outsiders pay the two squared distances. Central paired with an outsider is charged by companion tail second moment times central discrepancy. The latter is O(|δz|+|δD|+B) because total mass of a law difference is zero and central signed difference is determined up to the tail.

For the central update, clip each tail onto its own neighboring endpoint ±1 (leaving zero mass and total sign contrast unchanged). On clipped laws the exact recursion is G(z,D)=((3z²−D²)/2,(4/3+z)D), whose derivative at zero is diag(0,4/3). The error in comparing central differences across actual vs clipped updates is O(B+v(|δz|+|δD|)). Explicitly split the tensor difference into (Δ−Δ_clipped)⊗(P+Q) and Δ_clipped⊗[(P−P_clipped)+(Q−Q_clipped)]; Q pushforward does not increase unweighted total variation. The first is O(B), the second O(v(|δz|+|δD|)). The central observables 0-mass and sign contrast are bounded by that variation.

Choose any θ' strictly between 4/3 and √2. In difference norm max(|δz|,|δD|,A B), first choose A sufficiently large to suppress the B→central coefficient, then choose the neighborhood sufficiently small (v included) to suppress the central→tail coefficient A C v and the nonlinear derivative change. This gives per-level Lipschitz growth at most θ', for paths staying in the neighborhood. The reference stays there; the tilted law can be kept there by induction as long as its difference norm is vanishing uniformly, because tail moment difference is at most B and the two central coordinates stay small. In particular with τ=t/√N, fixed t, the maximum difference after j levels is O((θ'/√2)^j)→0. This bootstrap uses only a neighborhood estimate, not a global contraction of all rounding distributions.

## 3. Gaussian factorization and exact example

For N iid decorated blocks the real likelihood on the full tree product is precisely the product of the tilted seed laws. For every bounded function f of the reported count,

    E[f(K_j) exp(t G_N)]
      = (E exp(t G/√N))^N E_tilt[f(K_j)]
      → exp(σ²t²/2) E[f(Uniform{-1,0,1})].

The first factor by the exponential-moment Taylor expansion; the second by the preceding variation estimate and the reference ternary law. Tightness and uniform exponential integrability in t on compact sets identify all subsequential joint laws (Laplace uniqueness for the second coordinate conditional on each of the three limiting words). This supplies actual independence of the true normalized exact sum fluctuation, not just zero covariance or symmetry of errors. It immediately applies to the symmetric flat Gaussian entrance of the phase diagram decorated by its exact Gaussian macro, in the successive entrance-then-doubling limit; its joint reflection and finite moment assumptions are the same fixed-binade comparison. If a sequence has a small asymmetric perturbation, this theorem by itself does not quantify the needed finite-H rate.

For the simplest literal instance choose one factor identically 1 and the other uniformly one of three consecutive representable words in a single interior binade, with the center's significand odd. Products are exact and the Q chart is exact at all levels by dyadic scaling. Take G=X with values −1,0,1. The output count is exactly stationary uniform on those three words at **every** finite height. The tilted sign contrast derivative propagates exactly by (4/3)^j at the stationary law: the central derivative matrix is diag(0,4/3) and D'(τ)|₀=E X²=2/3. Consequently

    Cov(K_j, 2^−j/2 Σ_i X_i) = (2/3)(4/(3√2))^j.

Both marginal variances here are 2/3. Thus even the correlation is represented exactly, decreasing exponentially in depth (a power of the width). At the same time the correctly rounded dot is the central word with probability→1, and the actual tree still chooses that word only one third of the time.

More generally start with iid single-binade symmetric leaf values in centered stored units having support O(H), noncentral mass at least 1/2, and nonzero limiting scaled variance. At a fixed dyadic block of ≍H² leaves the centered block count has uniformly bounded fourth moment (centered independent scale sums) and the true centered block macro has uniform exponential moments by bounded iid products. The block state is exactly jointly sign-symmetric. Its noncentral mass is at least 1/2 by the exact v' lower bound in the phase theorem; the symmetric tail convergence and subsequent neighborhoods are uniform by the bounded second moment. Apply the same tilt to the growing number of independent critical blocks; additional fixed burn-in and uniform moment bounds justify the same estimates. The true whitened original macro has its usual Gaussian limit. The physical sign symmetry premise is substantial and automatic for this one-factor construction, not for general two-factor products merely because their limiting mean phase equals an odd integer.
