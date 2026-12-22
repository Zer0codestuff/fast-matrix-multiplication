# D788 — Priority correction for D786; matched post-ISSAC comparisons for D787

This updates, but does not rewrite, the audited D786 and D787 notes. Preserve the hashed mathematical artifacts.

## A. The real Frobenius value of D786 is prior art, not a discovery here

1. [Dumas–Pernet–Sedoglavic, ISSAC/arXiv 2402.05630v2](https://arxiv.org/html/2402.05630v2): §4 common-gauge restricted optimum and Eq. (36) equal `2√2+16/√3`; §5 Corollary 18 gives approximately 11.755 globally. They explicitly distinguish common-gauge optimum from experimental exploration of the full real orbit. That upper witness is also present in [DPS arXiv:2506.19405v1](https://arxiv.org/html/2506.19405v1), Proposition 28 and Eq. (98). Corollary 33 and §6 of the author's [HAL v1 PDF](https://hal.science/hal-04995684v1/file/strassenaccurate.pdf) retain the 2.6% gap; HAL PDF SHA-256 `2422214eb9f6d7e5c1dcb94f5d1ea14ea0124a6cb764a51b2b59b937a9c2cf0d`. DPS also point to [Grochow–Moore, arXiv:1612.01527, Eq. (22)](https://arxiv.org/abs/1612.01527) for a same-value group-orbit witness.
2. The [JSC 134:102524 version-of-record public Conclusion](https://www.sciencedirect.com/science/article/abs/pii/S0747717125001063), DOI 10.1016/j.jsc.2025.102524, now describes the 2×2×2:7 and 3×3×6:40 formulas as optimal in the tensor-nuclear/Frobenius setting. This public wording differs from HAL v1. The body of that paid version was not retrieved here; do not impute to it the exact statement of HAL or a proof mechanism not inspected.
3. **Decisive independent prior proof:** [Xie et al., arXiv:2609.26077v1, §3.2 and Appendix C](https://arxiv.org/html/2609.26077v1#S3.SS2). They state and analytically prove the *same* exact global `Γ_min=2√2+16/√3` for all exact real rank-seven formulas; Γ there is the sum of products of Frobenius norms, **not** D787's output max. Their proof uses geodesic convexity, a certified critical point of the DPS Eq. (98) representative, and de Groote. Their abstract contrasts with the previously unproved DPS optimizer historically; their body explicitly closes the gap. They also show that their squared-moment optimum `Φ=200/9` is attained by that same formula. No original claim here for closing the real Frobenius gap.
4. Related proof architecture prior art: the [Numaro November 2026 coefficient-mass publication](https://numaro.tech/research/strassen-stability-2026/) uses the one invertible + six rank-one Strassen atoms and per-axis triangle-product argument to prove the **entrywise l¹** mass minimum 32, not a Frobenius/Schatten or output-coordinate result; it also credits D'Alberto's 2014 nonstationary switching rule. D786's short geometric derivation is an independent real p=2 proof with the same broad triangle architecture seen in this different norm. The results not identified above as duplicates are all Schatten p, the complex extension (allowing all complex rank-seven factors), equality chart in this presentation, and the real subfield/integer arithmetic distinction. Do not equate any with lower arithmetic count or experimental accuracy.

## B. D787 baseline upgrade: exactly matched output norm and plain physical scheme

In [DPS follow-up arXiv:2506.19405v1, Table 1](https://arxiv.org/html/2506.19405v1#S3.T1), the `(p,q)=(∞,2)` column measures the same quantity as 2402 Eq. (32) used by D787, distinct from `γ₂` in 2506 Eq. (92). Its selected ordinary rank-seven accurate entry is 5.97. I extracted exact matrices of each ordinary rational/algebraic formula (Eq.98, 101–104), testing the displayed physical convention by all 64 Brent identities each, and measured the output max with exact rational square-root bounds. I also computed all three choices of output leg, since those are allowed translations of the same matrix multiplication tensor:

| 2506 equation | Printed output Γ, approximately | Best among original output-leg choices |
|---:|---:|---:|
| 98 (same earlier Eq.36) | 5.965952781626 | 5.965952781626 |
| 101 (dyadic) | 6.045084971875 | 6.045084971875 |
| 102 (orthogonal sparsification of 101) | 6.031888370750 | 5.961067977500 |
| 103 | **5.960348327150** | **5.960348327150** |
| 104 | 5.967250269221 | 5.965365247196 |

The strongest of these printed schedules is Eq. (103), not the earlier Eq. (36); exact D787 witness `Γ<5.107935` is >14.301% below Eq. (103). That percentage is against this specific **displayed** control. 2506 Eq. (106) is an alternative-basis inner map, not an ordinary physical formula by itself; its §5.7 explicitly precedes it with the coordinate maps to implement Eq. (98). Table 1's AltB reported error factors include a different preprocessing/postprocessing model; they are not mixed into this comparison. The authors' [pinned code repository](https://github.com/jgdumas/Fast-Matrix-Multiplication/tree/8d3f4339cd01c78fb1e939777453395b7c935281) includes the same Eq. (98) physical coefficient tables, with a sentinel for √3; no later rank-seven format of strictly improved matched Γ was identified there. The repository has distinct 4×4 accuracy work (not a rank-seven 2×2 comparator).

## C. Tougher control: every orthogonal-output regauging of all five 2506 witnesses

For each of those five shapes and each output mode, both physical rotations arbitrary. The two input Frobenius norms are invariant to all three orthogonal coordinate gauges. Determinant signs and orientation mod π/2 can be absorbed in signed row/column permutations of the output, so tan-half-angle parameters in [0,1] cover the whole case. In the exact checker I round each output coefficient down to a rational with denominator 1000 and separately certify each error <0.001; lower-bound each positive product of input norms by a rational with denominator 1000. At an exact rational rotation node the entry error from coefficient rounding is <4/1000 by expanding four terms (this bound intentionally leaves slack); threshold the resulting lower absolute bound at zero before multiplying by rounded-down positive weights. Each mode's maximum positive weighted sum on every one of the 513² nodes is >5.21, certified by integer comparison. All int64 products are bounded explicitly (the normalized approximate weighted Frobenius sum is <13 and each rational rotation denominator ≤2¹⁹; the combined denominator is ≤2³⁸). The Euclidean triangle inequality makes the actual coordinate proxy 13-Lipschitz in either output angle, using the computed upper weighted Frobenius sum <13; tan-half-angle doubles the bound and nearest-grid distance is ≤1/1024 in each parameter. Hence the continuous control satisfies
```
Γ > 5.21-26/512 = 33019/6400 = 5.15921875
```
over **all real orthogonal choices for all five printed gauges** (3,947,535 rotated nodes). D787 beats even that strengthened comparator, by at least 0.99% relative to the rigorous floor. This is not a bound for unrestricted nonorthogonal gauges, which is exactly the search space in which D787 moves. The independent all-Frobenius-minimizers barrier of D787 is a different control, with floor 5.17625. It remains meaningful even though real Frobenius optimality itself is prior art.

## D. 2026 metrics not to conflate

- Xie et al. §2–3 apply full atom Frobenius norms, `Σλ` or `Σλ²`, not max of weighted output entries. Their exact minimizer is DPS Eq. (98); the above control already covers its output rotations.
- Numaro's displayed one-step max uses **input l¹** norms, not input l². Its entrywise mass bound and switching guarantee concern a different per-step recurrence/objective. D787 has no claim of improving that coefficient or its recursive asymptotics. Nor is the 0.99% necessarily an experimental FP speed/accuracy improvement.
- This is a conservative strongest verified control in those exact sources. No universal survey or global optimum of D787 Γ claimed.

## Local replay

- Printed comparators `verify_D788_DPS_followup_output_comparators.py`, SHA `36ffc7a12cee92ac55020f712591e94ff44478308e579cd3e49dacdd0c5eaefe`; JSON `113dd8b16239e6d456cec05d00d22c6efdeef4028f57c59ebd2376edde242712`. Public MathML fetched read-only; its digest is in that JSON.
- Rotation comparator `verify_D788_DPS_followup_all_orthogonal_output_gauges.py`, SHA `371ef7ff089fb79f3c2f1a4a4911e2b6bb187042f6aed06fa89cf666455e6fde`; JSON `0565630bd85dbb649554462f82eff0bcc14c487f62b1455df15d18350ad54228`. Counts and proof only exact integers; approx minimum is printed for readability, not used to certify anything.
