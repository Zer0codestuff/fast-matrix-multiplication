# Complete rectangular matrix multiplication work, time, hop-energy and peak-power frontier on physical meshes

27 December 2026.

This determines the simultaneous resource tradeoff for **all rectangular matrix products on a fixed-dimensional nearest-neighbor mesh**: total field arithmetic, actual scalar hops plus arithmetic (a dynamic energy proxy), elapsed parallel time, and peak simultaneously active cells. Memory is literal: a fixed number of scalar slots per cell. The lower applies to arbitrary fixed interleaved exact formal rational arithmetic schedules, with divisions, nonlinear intermediates and recomputation, any coordinate placement, and even additional mesh volume. The upper uses a compatible physical layout and only unit-edge transfers.

The result applies whenever the actual square exponent over the field satisfies ω_F(1,1,1)<2+2/D, including D=2 and D=3 over every field by [Schönhage's 1981 sub-2.522 bound](https://doi.org/10.1137/0210032). It needs no explicit late spectral exponent hypothesis. Only the numerical example below uses the named late-2026 exact exponent statements. No new scalar matrix multiplication exponent, actual hardware energy measurement, analog-model impossibility or device speedup is claimed.

## Exact finite-size and exponent frontiers

For sorted index lengths x≥y≥z≥1, independently of which matrix is the output, Θ(xy) cells suffice to attain **both** optimal bounds simultaneously:

    time Θ((xy)^(1/D))
    total scalar arithmetic + unit-distance scalar hops Θ(xy z^(2/D)).

Thus the smallest index length controls the extra hop cost even when the largest mode is extremely rectangular. Additional mesh cells cannot improve these bounds.

The stronger statement determines the entire joint exponent region, including arithmetic work. Write index lengths as x≈n^a, y≈n^b, z≈n^c, a≥b≥c≥0, G=a+b. Let w,e,t,ρ be upper exponents on total arithmetic work, total arithmetic-plus-hop cost, elapsed time, and maximum active cells. Define

    e_* = min(e,ρ+t),
    u = min(G,D(e_*−G)), q = min(b,u/2), p=u−q.

The closed feasible region is exactly

    t ≥ G/D,
    e_* ≥ G+2c/D,
    w ≥ G−u+ω_F(p,q,c).

Here ω_F is the actual rectangular exponent over F (possibly unknown), and the upper attains any fixed positive exponent slack with the stated Θ(n^G) cells and sufficient constant density. Without a peak-activity budget, use e_*=e. The exact geometric lower uses a uniformly shifted spatial cube decomposition, local mixed-source rank, and the earlier published matrix-subspace extraction theorem; the upper uses a balanced mixed-radix placement, actual broadcast/reduction trains, disjoint reserved-space local rank recursion, and peak-activity throttling. Details and scope: [physical-mesh proof](PROOF.md), [peak-power proof](POWER.md).

## Why work and energy really differ

Conditional on the exact rectangular exponent of [Vassilevska Williams, Theorem 1](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) and the [OpenAI Nov24 square theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026), consider shape (a,b,c)=(2,1,1/2), D=3. The ordinary arithmetic exponent is 3. The optimal physical time exponent is 1, but:

| Requirement | Minimum resource exponent |
|---|---:|
| Total physical energy alone | 10/3 |
| Work at that minimum energy | 25/8 |
| Energy at ordinary optimal work 3 | 11/3 |

Both endpoints are attainable at the same optimal physical time. The ordinary work optimum is therefore **strictly incompatible with the energy optimum** on this mesh, even though neither separate optimum has a feasibility problem. The peak-active-cell coordinate is also exact: with minimum energy and no extra work restriction, t≥max(G/D,G+2c/D−ρ).

## Prior and reproduction

[Stout 2024/25, arXiv:2412.14441](https://arxiv.org/html/2412.14441v1), §3, already obtains the optimal square time on a 3D mesh, and credits Gentleman for the input-dependence distance lower. [Stout's 2006 manuscript](https://web.eecs.umich.edu/~qstout/pap/SPAA06power.pdf) already considers the square 2D cubic total-energy scale and activity/peak-power model. The new result is the all-rectangular, arbitrary-formal, exact joint work/total-distance/time/peak-activity theorem, not those existing square scales. [Valiant ITCS 2024](https://doi.org/10.4230/LIPIcs.ITCS.2024.96) discusses distinct analog/physics-inspired integer and Boolean models, outside this theorem. The earlier public [distributed resource frontier](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/04e36198ae9e66cea7d6c4fe9f6998b7c9eff011/results/distributed-matmul-resource-frontier) supplies the matrix-subspace degenerations; the [arbitrary fixed memory hierarchy](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/401284e4f5731f8b0da7254d286029fa8eedbc66/results/dense-matmul-arbitrary-memory-hierarchy) excluded geometric routing/latency/total hops. These inputs are credited, not rediscovered.

Run `bash replay_all.sh`. Both deterministic standard-library Python verifiers must produce byte-identical included JSON. Controls include 248 actual macro-route schedules, 17,316 literal physical scalar hops, 36,178 actual permutation hops, 44 literal rectangular product cases (790 entries), 15,600 translated-edge checks and 12,029 integer stationary support guards. The peak-activity replay includes 432 actual active-cell budget simulations, 95,436 scalar hops and 73,728 final/intermediate literal state cells. These finite exact controls exercise the constituent algorithms and identities; the mathematical proofs establish the asymptotic statements.
