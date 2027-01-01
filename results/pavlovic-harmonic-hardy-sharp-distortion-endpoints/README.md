# Sharp endpoint asymptotics of Pavlović's harmonic Hardy exponent

**Conservative significance: 8.5/10, pure theory. Independently checked continuous proof and exact replay; large-distortion upper explicitly conditional on a named recent preprint.**

For orientation-preserving harmonic K-quasiconformal disk homeomorphisms, with distortion at most K, let p₀(K) be the largest common Hardy exponent and k=(K−1)/(K+1).

The integrated results are:

- As K decreases to 1, p₀(K) = 1/2 − k²/2 + o(k²).
- For every fixed K>1, 1/(2K) < p₀(K) < 1/2.
- The reciprocal a(K)=1/p₀(K) is the largest attainable stationary-strip mean logarithmic growth. There exists an individual map with logarithmic radial growth exponent exactly a(K).
- As K tends to infinity, p₀(K) − 2/5 = Θ(1/log K). In particular the limiting value is 2/5. The upper growth bound a(K) ≤ 5/2 − 1/[160(1+log K)] explicitly uses the quantitative second-coefficient theorem in Zhong's December 26, 2026 preprint as a black box. The construction proving a(K) ≥ 5/2 − C/log K is unconditional. The sharp two-sided large-K conclusion is conditional on that quoted preprint theorem.

No formula for the intermediate fixed-K values, exact leading constant of the logarithmic deficit, or critical-endpoint Hardy membership is claimed. No numerical map implementation, GPU, LLM or measured performance claim is made.

## Complete proof and exact replay

Read the literal [author integration](source/README.md), [stationary near-conformal theorem](source/near_conformal/README.md), [large-distortion proof](source/large_distortion/ADDENDUM.md), [explicit parameters](source/large_distortion/PARAMETERS.md), and [sharp logarithmic rate](source/large_distortion/RATE.md). RATE is the authoritative strengthening of the earlier addendum's no-rate qualifier. All original files and nested manifests are preserved, without altering author bytes.

Run:

    shasum -a 256 -c SHA256SUMS
    bash source/replay.sh

Independent replay: all three BYTE_IDENTICAL, 333,602 total exact finite scalar checks. These are supplementary controls, not proofs of the analytic compactness or global univalence. See [independent review](REVIEW.md) for proof details, checked dependencies and limitations.
