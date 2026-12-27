# Complete matrix multiplication resource frontier across arbitrary fixed memory hierarchies

27 December 2026.

This extends the [complete distributed single-local-memory-tier resource frontier](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/04e36198ae9e66cea7d6c4fe9f6998b7c9eff011/results/distributed-matmul-resource-frontier) to **any fixed number of local memory levels**, determining simultaneous worst-processor arithmetic work, each separate memory capacity, each separate vertical traffic budget, and horizontal network traffic, for every dense rectangular shape. The lower allows arbitrary fixed formal field arithmetic schedules, with divisions, nonlinear intermediates, interleaving and recomputation. This is a joint characterization, not independent lower bounds on individual interfaces or a minimum of weighted sums.

The numeric exponents and the joint spectral lower depend explicitly on the late-2026 exact rectangular exponent and simultaneous contact-tripod statements of [Vassilevska Williams, Theorem 1 and Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) and [the OpenAI Nov24 spectral price convexity theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026). No new scalar matrix multiplication exponent or practical hardware speed claim.

## Exact shape criterion

Write A=(a₁,a₂,a₃) for the index exponents of the matrix product, v(X)=(X₂+X₃,X₁+X₃,X₁+X₂), s=v(A), G=max s. Use P=Θ(n^π) processors (π>0), each with L fixed local scalar stores of capacity Θ(n^μ_l), 0≤μ₁≤...≤μ_L. Field arithmetic occurs only in level 1. Each transfer is either between adjacent local levels or between outermost level L stores on distinct processors. Initial and final coordinates have balanced unique ownership in level L. The exponent of greatest work among processors is τ, vertical traffic budgets γ_l for l<L, horizontal traffic budget γ_L. Both directions count; no bit packing, adaptive addressing or arbitrary bypass transfers. Memory and processor exponents stay fixed, with arbitrary positive work/traffic exponent slack and sufficient memory constants. Compatible balanced layout can be chosen (no arbitrary preassigned below-ownership layout assertion).

Let ω(X) be the cited rectangular exponent, namely x+y for sorted x≥y≥z≥0 with z≤xy/(x+y), and (xy+xz+yz)^2/(4xyz) otherwise, with continuous zero cases. Necessarily μ_L≥max(0,G−π).

**Horizontal bandwidth covers balanced ownership**, γ_L≥max(0,G−π): feasible exactly when there exist nonnegative componentwise shapes

    A=B+X₁+...+X_L+D,  T_l=B+Σ_{j<l}X_j,
    max v(T_l) ≤ μ_l                          (all l),
    ω(D) ≤ π,
    Σ_{j=l}^L ω(X_j)+max v(T_l) ≤ γ_l         (all l),
    ω(B)+Σ_{j=1}^L ω(X_j) ≤ τ.                         (H0)

**Horizontal bandwidth below ownership**, γ_L<G−π: define I={i:s_i>π+γ_L}, the stationary modes. Feasible exactly when nonnegative shapes satisfy

    A=B+Σ_{j=1}^{L−1}X_j+D,  T_l=B+Σ_{j<l}X_j,
    D_i=0 for i∈I,  ΣD_i=π,
    v(T_L)_i≤γ_L for i∉I,
    max v(T_l)≤μ_l                            (all l),
    Σ_{j=l}^{L−1}ω(X_j)+max v(T_l)≤γ_l       (all l<L),
    ω(B)+Σ_{j=1}^{L−1}ω(X_j)≤τ.                       (H1)

These criteria handle arbitrary ordering of interface bandwidth budgets, including budgets smaller than their memory capacities, stationary modes, and hierarchies with inactive intermediate constraints. The one-level case reduces to the published J0/J1. No claim for a growing number of levels or networks with a specified topology/latency. The new nested support-body proof, active-interface elimination and stationary local-subspace argument are in [PROOF.md](PROOF.md).

## What the hierarchy changes

For square A=(a,a,a) all individual level bandwidth optima can be achieved simultaneously:

    μ_L≥max(0,2a−π),  τ≥max(0,9a/4−π),
    γ_l≥max(0,2a−8π/9,9a/4−π−μ_l/8)  for every level l.

For rectangles, **individually minimum horizontal and vertical traffic need not be simultaneously possible**, even ignoring arithmetic work. At A=(2,1,1), π=49/24, slow memory exponent μ₂=1 and fast μ₁=1/2:

* Least horizontal traffic exponent alone: **1**.
* Least vertical traffic exponent alone: **349/336** (about 1.03869).
* At the horizontal optimum, least vertical traffic exponent: **17/16** (1.0625).

The strict extra vertical exponent is 1/42. The reason is the horizontal endpoint forces an exactly square local slow shape, while the isolated vertical optimum comes from a different rectangular outer shape. The exact joint theorem proves the incompatibility. It is not a cache performance measurement or a claim that conventional square communication-avoiding algorithms have such an incompatibility.

Prior: [Ballard et al. 0905.2485](https://arxiv.org/abs/0905.2485) separate adjacent-level I/O/latency bounds; [Joint-Communication Optimal Matrix Multiplication with Asymmetric Memories (2025)](https://doi.org/10.1007/s11390-023-3489-y) conventional square combined horizontal+vertical objective; [Ju–Zhang–Solomonik 2107.09834v4](https://arxiv.org/abs/2107.09834v4) nested bilinear algorithms without recomputation; [Communication-optimal parallel recursive rectangular MM (2012)](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2012/Archive/EECS-2012-205.pdf) recursive scheduling. The earlier public formal sequential [9de4388](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/9de4388b4e143edf340c5334c56f55200302812f/results/dense-matmul-communication) and distributed [04e36198](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/04e36198ae9e66cea7d6c4fe9f6998b7c9eff011/results/distributed-matmul-resource-frontier) proofs are reused, not claimed new. The new part is the complete simultaneous hierarchy theorem for all formal tapes under the stated spectral hypotheses; classical hierarchical recursive algorithms themselves are known.

## Reproduction

Run `bash replay.sh`. Python standard-library exact arithmetic checks the nested support transformations/cap repairs, arbitrary ordering and relocation of level budgets, 45 literal recursive products across one to five physical stores and 24 stationary-grid products, including 236,785 adjacent-layer scalar moves, 9,503 actual horizontal messages, 2,091 literal exact output entries, zero horizontal movement for every stationary mode, and rational square/strict bandwidth-gap identities. Replay compares the included JSON byte-for-byte; the mathematical proof, not sample counts, supplies the asymptotic result.
