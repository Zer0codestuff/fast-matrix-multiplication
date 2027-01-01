# Independent review and release gate (2027-01-01)

**Conservative impact: 8/10, pure scalar extremal probability.** This is a sharp leading asymptotic in the full stated growing-arity, variable-coefficient mesoscopic regime, permitting arbitrary atom-containing and unbounded laws depending on both parameters. It is not a fixed-arity exact solution, a solution in the thin endpoint regimes, an optimization or sampling implementation, betting advice, or a hardware performance claim.

## Mathematical gate

For \(N,t\), \(1<t<N\), \(b=N-t\), \(s=\min(t,b)\), \(v=tb/N\), \(L=\log(t/\sqrt v)\), under \(s\to\infty\) and \(L=o(s)\) the exact raw deficit satisfies
\[
 t-N\sup_\mu\mathbb P_{\mu^{\otimes N}}
 (X_1+\cdots+X_{N-1}<(t-1)X_N)\ \sim\ \sqrt{2v L}.
\]
It includes fixed interior proportions, \(t=o(N)\) tending to infinity, and the other interior endpoint when \(b\gg\log N\). No moment or continuity requirement. A mathematical two-point law attains the leading term; no exact optimal finite law is asserted.

The sole release coordinator independently read and hostile-checked the literal full proof §§1–5. The strict comparison count \(W\) has nonnegative raw deficit \(t-W\) and the displayed ratio identity, including zero total mass, is exact. The two-point law uses the strict integer cutoff and the size-biased binomial tail with the correct ceiling. The binomial moderate-deviation estimate follows from the uniform relative shift \(o(\min(mp,m(1-p)))\), entropy Taylor expansion and a Stirling window of size asymptotic to standard deviation divided by \(\sqrt L\); the latter tends to infinity throughout the stated regime, giving a factor \(\exp(o(L))\). Small expected deficit forces an actual scalar scale by the deterministic tuple identity. The quantile-Chebyshev step calibrates all threshold counts relative to the smaller mean count, including atoms and population tail count zero; only finitely many reference endpoints are needed. The outlier-binomial and count-deficit guard gives the separate integrated large-sum bound for arbitrary unbounded laws. Conditional on exceptional coordinates, the finite product expansion of the normalized restrictions to the two scalar intervals has positive increments. The level fractions and their upper shadows are compared by exact double-counting, not a selection or sampling implementation. The good-coordinate counts and both binomial means are uniform to relative error \(o(s)\), so the moderate tail at the shifted cutoff has exponent strictly less than \(L\). The integrated failure-ratio bound forces almost every high target to have margin at least \((1-\varepsilon)a\sqrt{2vL}\); summing the nonnegative ratio gap yields the matching raw expected deficit. The argument applies to approximate optimizing sequences without assuming attainment. This is a self-contained mathematical probability proof, not an actual algorithm, use of data or model, or advice about real-world wagers.

## Current primary comparators

- [Bellec–Fritz, arXiv:2412.15179v5, latest arXiv revision September 12, 2025](https://arxiv.org/html/2412.15179v5), and the [published Monthly article, DOI 10.1080/00029890.2026.2702871](https://doi.org/10.1080/00029890.2026.2702871), introduce the general IID law supremum. The exact current arXiv §§2–4 give exchangeability bounds and a fixed-arity example; §5.2 explicitly distinguishes nonattainment for some finite laws. No growing-arity exact deficit there. Credit the underlying probability question, exchangeability approach and elementary Bernoulli lower examples; the novelty is the all-sequences matching scale and constant in the stated mesoscopic regime.
- [Zaytsev–Bellec, arXiv:2611.29223v1](https://arxiv.org/html/2611.29223v1), November 22, 2026, abstract and §1.1 state the exact four-variable constant, fixed two/three-summand intervals, and discontinuity findings. No equal high-arity mesoscopic asymptotic is stated. Their fixed-arity SDP/flag certificate and its construction are not used.
- [Wu–Peng, Hexagon 2611.01339v1](https://hexagonmath.org/2611.01339v1), November 29, 2026, direct author abstract gives the sharp fixed two-summand endpoint, distinct from a growing arity with both ceiling counts diverging. No claim is made for that endpoint or any related small companion.
- Current targeted exact-title and alternative self-normalized-sum, large-arity and moderate-deviation searches on January 1, 2027 found no equal theorem. No historical exhaustive priority claim is made. The author source and curator scope are pure abstract probability even though a historical paper used a gambling illustration; neither this theorem nor its verifier gives instructions for real wagers.

## Exact reproducibility

Author source SHA256SUMS:
c7fb0bc714878f1451e50b3253e990a9bd9594302446800bd36e45765f67eeb3

Literal README SHA256:
8679d9b4204ad05b7b9a3b20fb2d446405de53271865c598678e0d24b40ac2fb

Independent on the Mac: all four original files SHA pass, default Python replay byte-identical to evidence.json. Author's exact replay also passed. There are 3,373,163 actual counted finite rational controls, including 217,797 literal tuple-deficit identities, 218,097 strict successful-coordinate counts, 20,655 each two-point raw deficit and associated size-biased binomial-tail checks, 575,184 exact finite layer-tail inequalities, 743,442 upper-shadow margin fractions, 489,345 upward-level inequalities, and 55,986 literal subset sums. All are deterministic exact finite arithmetic, not random samples, approximate extremal-law search, or an analytic proof by testing.

The four source files are byte-preserved and the author manifest is retained verbatim as AUTHOR_SHA256SUMS. The new curator manifest covers all six release files. The original, including earlier preliminary siblings, is unchanged. No optional fixed-arity endpoint, thin-regime extension, or derivative is included. This conservative theory score does not require user alert or Lean formalization.
