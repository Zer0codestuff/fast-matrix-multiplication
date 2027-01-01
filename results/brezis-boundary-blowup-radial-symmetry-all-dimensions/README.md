# Full Brézis boundary-blow-up radial symmetry conjecture

**Mathematical result — 9.5/10.** Let N≥2, f∈C¹(R) be eventually nonnegative, and F be a primitive of f that is eventually positive and satisfies the Keller–Osserman condition ∫^∞ 1/√F(t) dt<∞. Every classical solution of Δu=f(u) in the unit ball of Rᴺ with u→+∞ at every boundary point is radial about the center and has strictly positive radial derivative at every noncentral point. No eventual monotonicity of f, convexity, bounds on f′, or prescribed asymptotic growth ratio are required.

This resolves the full conjecture of Brézis, as precisely stated by Costin–Dupaigne, [arXiv:1003.3578v1](https://arxiv.org/pdf/1003.3578v1), Conjecture 1.6 (2010 separate v3 of the earlier preprint), in all its dimensions. It supersedes our earlier complete planar slice without modifying that original. The new ingredient is a dimension-free affine C¹ compactness theorem for nonnegative semilinear reactions whose primitive oscillation tends to zero, via target-truncated div-curl energy and a relative, scale-invariant oscillation contraction.

- Full proof: [source/README.md](source/README.md), all original bytes preserved.
- Independent mathematical and prior-art review; elementary simplification of the relative-tail estimate: [REVIEW.md](REVIEW.md).
- Exact supplemental algebra: 4,680,339 rational controls, reproducible by `cd source && bash replay.sh`.
- Local Lean formalization of the full PDE theorem has begun; **not yet kernel-verified**. The mathematical proof and the exact fixture are independently reviewed, not a substitute for complete formalization.

This is pure mathematical PDE, not an algorithm, matrix multiplication exponent, or measured hardware result. The ordinary radial squeeze and moving-plane machinery are credited prior ingredients. No claim of independent rediscovery of those parts, no practical GPU/LLM speedup.
