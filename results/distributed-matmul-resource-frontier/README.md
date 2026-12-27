# Complete distributed matrix multiplication work, memory and scalar communication frontier

27 December 2026.

For matrices of sizes `ceil(n^a1) × ceil(n^a2)` times `ceil(n^a2) × ceil(n^a3)`, this result characterizes the simultaneous **worst-processor arithmetic work, local scalar memory and scalar traffic exponents**, for every rectangular shape and every polynomial processor count, in a distributed formal straight-line arithmetic model. The necessary lower bounds permit arbitrary interleaving, recomputation, nonlinear intermediate words and divisions by nonzero formal expressions, not only a fixed recursive bilinear algorithm. The matching algorithms use typed-block recursion and, in the stationary regime, ordinary slice grids with balanced compatible placement.

The explicit numerical formulas and the ownership-covering J0 lower bound are conditional on the late-2026 exact rectangular arithmetic exponent and spectral contact assertions of [Vassilevska Williams, *The exponents for rectangular matrix multiplication are also tight*, Theorem 1 and Lemma 3](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf), and the [OpenAI November 24 spectral price convexity theorem](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026). The new mixed-source localization, matrix-subspace degeneration and neighborhood quotient are elementary, over arbitrary fields. In particular, J1 (all below-ownership cases) is unconditional when expressed in terms of the actual arithmetic exponent ω_F, even if its numerical value is unknown. We do not claim a new ordinary arithmetic exponent or actual hardware/network timing improvement.

## Exact exponent frontier

Let A=(a₁,a₂,a₃)≥0, v(x)=(x₂+x₃,x₁+x₃,x₁+x₂), s=v(A), G=max_i s_i. Use P=Θ(n^π) processors (π>0) and M=Θ(n^μ) scalar words per processor. The maximum work and the maximum total sends-plus-receives per processor are n^(τ+o(1)) and n^(γ+o(1)), respectively. Inputs start with one owner each and outputs end with one owner each, balanced by mode. There is no separate private slow memory, scalar packing, adaptive addressing or finite-field pointwise-only correctness. Feasibility is closed in the work and traffic exponents (arbitrarily small positive slack); memory and processor exponents stay fixed with sufficient constants. Below ownership the layout can be chosen; arbitrary prescribed layouts are not claimed there.

For x≥y≥z≥0 let

    ω(x,y,z) = x+y                         if z≤xy/(x+y),
              (xy+xz+yz)^2/(4xyz)          otherwise,

with permutation symmetry and the continuous zero cases. This is the cited exact rectangular exponent, not a result of this work. Necessarily μ≥max(0,G−π).

**Case I: traffic covers balanced ownership**, γ≥max(0,G−π). The entire joint frontier is feasible if and only if there are componentwise nonnegative B,C,D with A=B+C+D such that

    max v(B) ≤ μ,
    ω(D) ≤ π,
    ω(C) + max v(B) ≤ γ,
    ω(B) + ω(C) ≤ τ.                         (J0)

**Case II: traffic is smaller than the largest balanced ownership**, γ<G−π. Define I={i:s_i>π+γ} (stationary modes). Feasible if and only if there are B,D≥0, A=B+D, such that

    D_i=0 for i∈I,
    sum D_i=π,
    v(B)_i≤γ for all i∉I,
    ω(B)≤τ.                                 (J1)

The entire Case II holds without the contact theorem if ω(B) is replaced by the true (possibly unknown) field-arithmetic exponent ω_F. Here max v(B)≤μ follows automatically, and ω(D)=π because at least one component of D is zero. When all three modes are stationary, J1 is impossible. When exactly two are stationary, the remaining index is sliced along π and the small mode must fit the traffic budget. When exactly one i is stationary, set m=s_i−π and assign `min(m/2,min(a_j,a_k))` to the smaller remaining axis, and the rest of m to the larger, retaining a_i. This gives the simultaneous least traffic and least work within that stationary set. No dense rectangular subset assumption on a processor's input/output coordinate ownership is needed.

For square A=(a,a,a) this yields the full frontier in this model:

    μ ≥ max(0, 2a−π),
    τ ≥ max(0, 9a/4−π),
    γ ≥ max(0, 2a−8π/9, 9a/4−π−μ/8).

For a rectangular example A=(2,1,1), π=49/24, μ≥1, the least communication exponent is 1, but the least maximum-processor arithmetic exponent at that endpoint is 9/8, versus 13/12 for unconstrained arithmetic-optimal scheduling. The strict gap 1/24 illustrates why separately optimizing work and communication does not generally solve the rectangular joint problem. In the stationary example A=(4,1,1), π=1 and μ≥4, the optimal communication exponent is 2 despite balanced ownership of exponent 4, with arithmetic exponent 49/12 at that endpoint.

## Proofs and reproducibility

* [Traffic covers ownership: arbitrary interleaved-epoch lower and matching depth-first/breadth-first/local upper](traffic-covers-ownership/README.md).
* [Two or three stationary modes: nonuniform contact-face saturation, impossibility and sharp shared-index slicing](two-stationary-modes/README.md).
* [Exactly one stationary mode: local mixed-source and matrix-subspace tensor extraction](one-stationary-mode/README.md). Section 4 of this proof establishes J1 for all stationary sets without the contact theorem, independently of the face proof. It also proves a separate general lower for arbitrary matrix subspaces W tensored with an identity, by row/column compression, separable Laurent pivot degeneration to a bipartite mask, and polychromatic neighborhood quotient to a rectangular multiplication. No assumption of an actual dense rectangle within W is made.

The first proof explicitly builds on the previously posted [sequential joint formal arithmetic/traffic theorem](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/9de4388b4e143edf340c5334c56f55200302812f/results/dense-matmul-communication/joint/README.md) and that release's one-sided distributed spectral lower. Classical communication-optimal parallel recursive algorithms and graph/rank expansion lower bounds ([Ballard et al. 2012](https://arxiv.org/abs/1209.2184), [parallel recursive rectangular matrix multiplication](https://www2.eecs.berkeley.edu/Pubs/TechRpts/2012/Archive/EECS-2012-205.pdf), [Ju–Zhang–Solomonik 2107.09834v4](https://arxiv.org/abs/2107.09834v4)) are credited inside the proofs. In particular BFS/DFS recursion and stationary slice grids themselves are not novel. The result is a matching resource characterization for **arbitrary formal schedules** under the named exact-exponent hypotheses. Gupta–Suomela–Vahidi's [2606.04652v2](https://arxiv.org/abs/2606.04652v2) concerns low-bandwidth bit messages/rounds, not this field-scalar work-memory-traffic frontier.

Run `bash replay_all.sh`. The three deterministic verifiers use exact field/integer/rational arithmetic and compare their output byte for byte with the included JSON. Controls include 80 literal distributed recursive multiplication schedules, 1,125 literal stationary slice products, 277 matrix-subspace instances over four fields, 30 genuinely multicolor masks, exact nonzero remote mixed-source and incoming-port map examples, 212,835 exact nonuniform stationary-set cap implications, and rational exponent identities. They are checks of finite identities and actual small computations, not a substitute for the analytic proofs or the named spectral inputs.
