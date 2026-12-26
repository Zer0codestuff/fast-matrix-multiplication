# No fixed number of Walsh sign rounds achieves Gaussian high-confidence width

This companion concerns exactly the independent diagonal fair-sign/normalized Walsh transform repeated t times, followed by a single independent uniform coordinate subset without replacement. It uses no product sketch, nonlinear aggregation, additional permutations, or other randomizing matrices. Let K_t(r,epsilon,delta) denote the worst-ambient prescribed uniform width as in [README.md](README.md), L=1+ln(1/delta), r<=L, epsilon below a fixed absolute constant.

**For every integer t>=1**, the actual law has the lower bound

    K_t(r,epsilon,delta) >= c [ L/epsilon² + (L/t)² ].

For t>=2 the main proof's two-round upper applies verbatim after conditioning on the first t-2 orthogonal transforms:

    K_t(r,epsilon,delta) <= C [L/epsilon² + L²/epsilon].

Consequently at any fixed allowed distortion epsilon every fixed positive number t of rounds has worst-ambient width Theta_t(L²). More quantitatively, achieving the Gaussian width O(L) at fixed epsilon for all ambients and even r=1 requires t=Omega(sqrt(L)). With variable epsilon the same argument requires t=Omega(epsilon sqrt(L)) whenever the confidence term of the Gaussian benchmark is L/epsilon². Constants in these necessary conditions can depend on the target uniform Gaussian-width constant (and, for the fixed-distortion formulation, the chosen distortion). These are not assertions of sufficiency for that number of rounds.

Proof. The universal JL lower of Kane–Meka–Nelson Theorem 3 already supplies c L/epsilon², as in the main proof. It therefore suffices to establish the other term when t<=c0 sqrt(L), with small fixed c0: otherwise (L/t)²<=L/c0² and is absorbed by the JL term. For L large choose a power-of-two s between c1 L/(2t) and c1 L/t, with small fixed c1 and c0 much smaller than c1. Then n=s² is a Walsh dimension, n>=L>=r. Write the coordinate group as H x K with both factors of size s. Let the fixed input v have entries 1/sqrt(s) on H x {0}, zero elsewhere.

If a sign diagonal is +1 on the current vector's support (no constraints on its other signs), the next Walsh transform exchanges uniform support H x {0} and {0} x K. This follows by the elementary finite character sum over a subgroup, since the two groups are annihilators and the normalization is 1/sqrt(n)=1/s. The support size remains exactly s and the nonzero amplitude remains 1/sqrt(s). Require this sign event independently at each round, always on the known alternating support. Its probability is exactly 2^(-ts), at least exp(-L/16) for sufficiently small c1. This is the actual full transform of the same single input; the input and required event do not depend on the sample.

For k<=n/2, independently sample k distinct coordinates. The probability of omitting every coordinate of the final support is at least

    product_{i=0}^{k-1} (1-s/(n-i))
        >= (1-2/s)^k >= exp(-4k/s) >= exp(-2s)

for s>=4. By reducing c1 this is at least exp(-L/8). On the joint event, the actual sketched vector is identically zero; squared norm distortion equals one regardless of epsilon<1. The probability exceeds delta for sufficiently large L. This proves K_t >= n/2 = Omega((L/t)²), extending v to a fixed rank-r space within that actual n. Combining with the independent L/epsilon² lower gives the displayed formula with universal constants, including the omitted larger-t case. Full sampling remains exact.

For t>=2 condition on the earlier t-2 sign and Walsh layers. Orthogonality makes their output a fixed isometry in the conditional experiment. The last two sign/Walsh layers remain independent and have exactly the law in the main proof, including their independent final sampling. Thus the same upper applies uniformly. For t=1, use main (A) at fixed epsilon and r<=L; for t>=2 use the displayed upper. Holding t,epsilon fixed gives matching Theta_t(L²) as L grows. If a family of t=t(L,epsilon) could deliver uniform width C L/epsilon², the lower just proved implies t>=sqrt(c/C) epsilon sqrt(L). Nothing here establishes a sufficient growing t, nor excludes different distributions or independent sketch repetition/aggregation.

Fresh direct prior gate: this extends the exact repeated-Walsh distribution in Yang [2609.13946v1](https://arxiv.org/html/2609.13946v1), not the already solved constant-confidence TR-01. The related Zilca–Mendelson [Approximating Uniform Random Rotations by Two-Stage Structured Hadamard Rotations in High Dimensions, arXiv:2604.23418v2](https://arxiv.org/abs/2604.23418v2) concerns Gaussian/Haar marginal approximation and full-vector Wasserstein separation, not the high-confidence prescribed sample width or number of sign/Walsh rounds needed to reach it. Block homogenizers [2612.18422v1](https://arxiv.org/html/2612.18422v1) use other sketch distributions, as credited in the main proof. Fresh late-2026 arXiv/GitHub high-confidence multi-round searches found no equal-scope width statement. The elementary subgroup identity itself and one-round coupon obstruction are classical and credited; novelty is the all-round quantitative implication. Exact small controls in verify_layers.py test literal repeated Walsh transforms, alternating support, hypergeometric omission, and combined exact event probability. They do not empirically validate asymptotic probability inequalities.
