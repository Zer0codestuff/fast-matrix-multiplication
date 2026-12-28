# Horizon-free robust row solves with one-sample quantiles and genuine linear convergence

**Theorem (December 28, 2026).** There is an adaptive, corruption-magnitude-independent, relaxed row-projection solver for sparsely corrupted consistent linear equations. Under the explicit data margins below, it consumes a constant number of fresh row samples per update, solves with unconditioned expected squared error decreasing exponentially in the number of row reads divided by the dimension, and has an all-time high-confidence and almost-sure geometric envelope. It needs no initial error/parameter-norm bound, no preselected horizon, no trusted rows and no bound on corrupted responses. It works for a fixed arbitrary adversarial support on a deterministic robust frame, and for streaming spherical rows with conditional Massart corruption at **every rate β<1/2**, the information-theoretic boundary. The algorithm is a quantile-controlled **clipped/relaxed** Kaczmarz variant with a trust ball and a self-correcting radius; it is not the unmodified full projection QRK.

**Direct current prior gate.** Cai–Chen–Ma–Wu, [arXiv:2507.15185](https://arxiv.org/abs/2507.15185), prove sharp horizon-dependent D=Θ(log T/log(1/β)) for original subsampled QRK. Chen–Liu–Needell–Yuan, [arXiv:2612.37943](https://arxiv.org/pdf/2612.37943), Dec22 2026, give a fixed partition D=Θ(log m/log(1/β)) infinite-horizon guarantee; their Remark 4.5 explicitly asks whether a different QRK variant can use D≪log m/log(1/β). Battaglia et al., [arXiv:2608.27968](https://arxiv.org/abs/2608.27968), develop finite-horizon Massart QRK at logarithmic batch size and explicit tolerable corruption (approximately 7% in their stated setting). Jeong–Needell–Rebrova, [arXiv:2403.01204v2](https://arxiv.org/pdf/2403.01204), Thms3–4 and Remarks6–8, already reach the sharp strict-majority Massart threshold by sign-SGD with a known-horizon exponential step schedule, but their stated rate is exp(-cT/(n log²T)) up to a prefactor. Remark8 explicitly acknowledges finite-horizon dependence. Classical sharp-function stochastic geometric schedules, e.g. Davis–Drusvyatskiy–Charisopoulos [1907.09547](https://arxiv.org/abs/1907.09547) and earlier RSGD [1510.01444](https://arxiv.org/abs/1510.01444), are credited: fixed-radius progress via bounded stochastic subgradients is not new. Adaptive hard thresholding and TORRENT are distinct full/batch or oblivious-noise algorithms. Novembre 2026 weighted RK [2611.03889](https://arxiv.org/abs/2611.03889) uses threshold-weight conditions and adaptive median weights. Direct current arXiv/GitHub/title searches before and after the proof found no equal-scope truly log-free, infinite-horizon, arbitrary-scale, unconditioned robust row-action theorem. The new mechanism is the coupled noisy radius controller and uniform potential contraction, allowing infinitely many erroneous tests instead of a union bound over all quantiles. The original QRK lower bounds are valid and not contradicted.

## 1. Data model, explicit algorithm, constant-size radius test

Dimension n≥1; observations (a,b), ||a||₂≤1, b=aᵀx_*+c. Conditional on the entire history before any row draw, assume for all v∈R^n:

    E[(aᵀv)²] ≤ L² ||v||²/n,
    Pr(|aᵀv| ≥ a₀ ||v||/sqrt(n)) ≥ p  (v≠0),
    Pr(c≠0) ≤ β,   p>2β,
    E[|aᵀv| 1_{c=0} − |aᵀv| 1_{c≠0}] ≥ μ ||v||/sqrt(n).       (1)

Here L>0, a₀>0, 0<p≤1, μ>0 are available conservative bounds, and c can be arbitrarily large, chosen after seeing a (and past). For fixed A with uniform i.i.d. row draws, these are deterministic finite averages; corruption support and values may be arbitrary fixed. In streaming the same inequalities are conditional, so no independence of corruption decisions over time is required. Fresh row randomness satisfies the conditional hypotheses. Cap μ by 1. All work below is ordinary exact-real scalar/vector arithmetic, not a finite-word stability or hardware-speed claim.

Choose

    d=p−2β >0,  h=2L/sqrt(d),
    K=max(1,2h/a₀),  ν=min(1,a₀,(p−β)μ),
    D=ceil(log(512)/(2(3d/8)^2)),
    N=ceil((128n/ν²) · 32(K+1)).                              (2)

The algorithm keeps current x and a positive radius R, initially ANY x₀ and ANY R₀>0, even if R₀ is a poor estimate of ||x₀−x_*||. No knowledge of x_* is used. At each epoch:

1. At x take D fresh rows, and count observed residual magnitudes strictly exceeding hR/sqrt(n). If the fraction is at least β+5d/8, **grow**: keep x unchanged and set R←2R.
2. Otherwise **shrink**: freeze the current x as the anchor x_c. Make N relaxed row steps with η=ν R/(512 sqrt(n)). For each step at z, draw a fresh one-row quantile sample (a',b') and set τ=min(η, |a'ᵀz−b'|). Draw one more fresh (a,b), form r=aᵀz−b, clip r to [-τ,τ], and take

    z_new = projection onto B(x_c,K R) of [z − a clip(r,[-τ,τ])].       (3)

   Start z=x_c. Set x to final z, R←R/2. The step before trust projection is a relaxed Kaczmarz projection on the observed row when ||a||=1, with coefficient in [0,1]; for smaller ||a|| it is an underrelaxed row projection. The trust projection is explicit Euclidean ball projection. The one-sample quantile is literal and always clipped by η. A simpler one-row version sets τ=η; the proof also covers it. The epoch tester is O(1) rows and each actual row update uses only D_inner=1 quantile row plus its update row. No full residual vector or partition is computed.

For e=||x−x_*||≤R, the probability of a large observed residual in the radius test is at most β+L²/h²=β+d/4, using Markov on clean rows and allowing every bad row. For e≥K R, all clean rows with |aᵀ(x−x_*)|≥a₀ e/sqrt(n) exceed the threshold because a₀K≥2h. Their probability ≥p−β=β+d. Thus the respective means lie at least 3d/8 below/above the test threshold. The conditional form of Hoeffding for bounded Bernoulli observations whose conditional means are each on the specified side gives probability at most exp(-2D(3d/8)²)≤1/512 of a wrong decision in either regime. This follows by the usual conditional exponential-mgf argument and iteration, so does not require independent adversarial responses. When R<e<KR either decision is allowed. Crucially we NEVER condition the entire run on tests being correct.

## 2. Bounded inner epoch from an appropriate scale (exponential Lyapunov)

Suppose a shrink starts with e≤KR, so x_* lies in its trust ball. For a current z inside the ball put u=z−x_*, Z=||u||. Projection onto that ball cannot increase distance to x_* and has movement at most η (the preceding z is already in it). Let r=aᵀu−c. For clean rows,

    (aᵀu) clip(r,[-τ,τ]) = |aᵀu| min(|aᵀu|,τ)
                       ≥ τ|aᵀu|−τ²/4,                      (4)

by completing a scalar square; for corrupted rows the left side is at least −τ|aᵀu|. The squared step length is ≤τ² since ||a||≤1. Conditional on the just-observed threshold τ, the next row still obeys (1). Thus

    E[Z_new² | z,τ,history] ≤ Z²−2τ μ Z/sqrt(n)+(3/2)τ².     (5)

For the one-sample threshold, if Z≥η sqrt(n)/a₀, a clean quantile row satisfying the small-ball event has |r'|≥η, so E[τ|history,z]≥(p−β)η. The one-row variant has Eτ=η everywhere. Consequently for either variant,

    E[Z_new² | z,history] ≤ Z²−2ην Z/sqrt(n)+(3/2)η²
                             when Z≥η sqrt(n)/a₀;           (6)
    E[Z_new² | z,history] ≤ Z²+(3/2)η²  always.

Every move satisfies |Z_new−Z|≤η. We prove a fourth-moment inner bound with O(K n/ν²) steps, not O(K² n/ν²) from a crude quadratic contraction. Put

    B=2η sqrt(n)/ν,   w=sqrt(Z²+B²),
    λ=ν/(16η sqrt(n))=32/R,
    α=ν²/(128n).

Because ν≤a₀, Z≥B implies applicability of (6). Concavity of sqrt gives E(w_new−w)≤E(Z_new²−Z²)/(2w). If Z≥B, Z/w≥1/sqrt(2)≥2/3 and η²/w≤ην/(2sqrt(n)). Hence

    EΔw ≤ −(2/3)ην/sqrt(n)+(3/8)ην/sqrt(n)
        ≤ −ην/(4sqrt(n)).
     
For Z<B use the always bound, obtaining EΔw≤3ην/(8sqrt(n)). Also |Δw|≤η (scalar w is 1-Lipschitz in Z). Since λη=ν/(16sqrt(n))≤1/16, the elementary Taylor enclosure exp(t)≤1+t+t² for |t|≤1/16 gives

    E exp(λΔw) ≤ 1−α when Z≥B,
    E exp(λΔw) ≤ 1+4α when Z<B.

Check the first: −ν²/(64n)+ν²/(256n)=−3ν²/(256n)≤−α. The second: 3ν²/(128n)+ν²/(256n)≤4α. In the small region λw≤sqrt(2)/8<1/4, so exp(λw)≤2. Uniformly, with G=exp(λw),

    E G_new ≤ (1−α) G +10α.                                  (7)

This uses no good-test conditioning within an epoch, and no maximum over a time horizon.

Initially Z≤KR and B=R/256, so λw≤32(K+1). The prescribed N makes (1−α)^N G_initial≤1. Iteration of (7) gives E G_final≤11. From exp(λZ)≥(λZ)^4/24,

    E Z_final⁴ ≤ 264 (R/32)^4 < R⁴/1024.                     (8)

This fourth moment is crucial for the controller. Even a shrink at the wrong scale is safe: x_* may be outside the ball, but every point of the epoch remains within KR of its old anchor. Therefore for arbitrary starting e, deterministically Z_final≤e+KR and each intermediate distance obeys the same bound. No catastrophic error can result from any combination of corrupted quantile rows/responses.

## 3. Global self-correcting scale: genuine unconditioned exponential rate

Consider the positive potential W(x,R)=R²+16||x−x_*||⁴/R². It satisfies W≥8||x−x_*||² and W≥R² by AM–GM. It is an analysis device, not evaluated by the algorithm.

On a grow with e≥R, set z=e/R≥1. Its ratio W_new/W=(4+4z⁴)/(1+16z⁴)≤8/17<1/2, by direct monotonicity in z⁴. A grow at any e has W_new≤4W.
On a shrink with e≤KR, conditional on the entire history and test result, (8) gives E W_new=R²/4+64 E Z_final⁴/R² <(5/16)R²≤W/2. If e>KR, the deterministic safe bound Z_final≤e+KR≤2e gives W_new≤64 W.

There are only three cases: e≤R, R<e<KR, and e≥KR (the equality endpoints satisfy both applicable bounds). The first has a good shrink except with probability ≤1/512 by §1, the last has a good grow except with that probability, and in the middle both choices contract. Combining conditional expectations,

    E[W_{j+1} | history] ≤ (1/2+64/512) W_j = (5/8) W_j.     (9)

No summable-failure schedule, rejection of bad paths, magnitude bound, or initial trust bound is needed. A bad test can reduce R when e≫R, but the next good grow reduces the large e⁴/R² term. Conversely an excessively large R is reduced at a good shrink. This is the new self-correcting scale mechanism. Since W₀ is finite for every starting x₀ and every R₀>0,

    E||x_j−x_*||² ≤ (5/8)^j W₀/8.                            (10)

There is an all-epoch high-confidence event: by Markov,
Pr(W_j > (6/δ)W₀(3/4)^j) ≤ (δ/6)(5/6)^j; sum over all j≥0 is δ. Thus with probability ≥1−δ the bound holds simultaneously over the infinite run. Almost-sure exponential convergence follows as well (Borel–Cantelli). During any inner epoch, distance≤e_j+KR_j, and its square≤(1/4+2K²) W_j, so the same envelope applies up to an explicit constant to every actual intermediate iterate, not just restarts.

Each epoch consumes at most D+2N rows; pad rejected/grow epochs by ignoring the rest of that many stream labels if exact equal-time indexing is desired. Thus after T actual row reads (including harmless padding), taking j=floor(T/(D+2N)) yields

    E||x_j−x_*||² ≤ (W₀/8) exp[-c floor(T/(D+2N))].

D=O(d^-2), N=O(K n/ν²). For fixed data-geometry margins and corruption fraction the denominator is O(n), with NO log T, log m, log log accuracy, or conditioning on all quantiles being good. For the one-row version replace 2N by N. Bounds are unconditional expected squared error; the optional high-confidence bound costs only log(1/δ) epochs, not higher D or a predetermined horizon. The rate parameter contains explicit data margins, not an unrestricted promise for every coefficient matrix. Relative accuracy to a scale comparable to ||x₀−x_*|| follows in O(n log(1/ε)) rows for fixed margins. If R₀ is arbitrary, the starting scale W₀ explicitly accounts for mismatch; the algorithm never needs W₀. This distinguishes actual scale-free execution from a stopping theorem which is given the initial solution norm.

Optional certified stopping at a prescribed absolute ε: whenever an epoch radius goes below ε/K, use an independent tester at scale ε/K, with wrong-decision probability δ/(2a²) for attempt index a=1,2,… (increase only this tester size accordingly). Accept a small result. For any e≥ε the small result is a false acceptance with that bound, so union over attempts gives failure <δ. On the almost-sure convergence event, eventually e≤ε/K and R≤ε/K and each subsequent test has large conditional probability of acceptance. Thus it stops almost surely with the stated confidence. This optional final certification is separate from the constant-size epoch/controller rate.

Arithmetic: dense row reads/updates cost O(n) per row; live memory O(n+D), streaming D counts only one scalar. For sparse fixed rows, maintain displacement z−x_c as a global scalar times a vector, its norm squared by local sparse increments; the ball projection simply rescales the scalar. The epoch anchor is materialized in O(n) work and no m-sized residual bank is needed. This is exact-real arithmetic; no claim about unchecked tiny scalars in finite precision.

## 4. Consequences: arbitrary fixed support and optimal Massart threshold

For a fixed deterministic frame with the first two conditions (1), any arbitrary support of at most βm corrupted normalized rows satisfies the last condition with

    μ ≤ a₀ p − 2L sqrt(β)

whenever the right side is positive, since the total absolute projection average is ≥a₀ p ||v||/sqrt(n), and Cauchy bounds the absolute contribution of all bad rows by L sqrt(β)||v||/sqrt(n). The theorem also accepts a sharper actual robust L1 margin without requiring this crude sufficient estimate. No assumption on how the corrupted values depend on A or x_* is needed. In particular Gaussian/spherical incoherent frames with sufficiently many rows have constant such margins with high probability (by standard covariance and small-ball concentration; the deterministic theorem itself requires only (1)).

For streaming real spherical measurements a uniform on S^{n−1}, suppose fresh a has this conditional distribution and Pr(c≠0 | a,history)≤β<1/2. The conditional signed absolute margin is at least (1−2β) E|aᵀv|. Since E Z²=1 and E Z⁴=3n/(n+2)≤3 for Z=sqrt(n)aᵀv/||v|| (n≥1, including the two-point sphere), Hölder yields E|Z|≥1/sqrt(3). Thus take μ=(1−2β)/sqrt(3), L=1.

For every 0<t≤1/2 and n≥2, Pr(|Z|<t)≤2t. Indeed for n≥3 the first-coordinate density is c_n(1−s²)^((n−3)/2); the normalization integral over |s|≤1/sqrt(n) has length 2/sqrt(n) and integrand≥1/2, so c_n≤sqrt(n), and the bound follows from the maximum. For n=2 the explicit density 1/(π sqrt(1−s²)) gives the same bound on |s|≤1/(2sqrt(2)). For n=1 |Z|=1. Hence take a₀=(1−2β)/8, p=1−2a₀, p−2β≥3(1−2β)/4, ν comparable to 1−2β. Constants in (2) are finite for every β<1/2, e.g. K=O((1−2β)^(-3/2)), yielding O(n(1−2β)^(-7/2)+(1−2β)^(-2)) row reads per epoch. This is not a claim of optimal dependence on the remaining corruption gap; it is log-free in total work/time for every fixed strict majority and achieves the optimal admissible threshold.

At β=1/2 the information-theoretic obstruction is immediate: pick two distinct x_* and x_†. Conditional on each a, use y=aᵀx_* or aᵀx_† with equal probabilities. The observation law is identical under the two choices of true parameter and each satisfies the allowed corruption probability. No estimator can uniformly converge to both. The claim is for arbitrary conditional Massart values, not the easier symmetric oblivious model which can tolerate other noise proportions.

The prior finite/logarithmic-horizon guarantees and classical sharp-function methods are fully credited. The new theorem removes the time-dependent logarithms without a rare-event truncation and allows arbitrary initial scale using constant-size observed residual tests, a genuine single-row relaxed numerical solve, and the explicit fourth-moment self-correcting potential. No claim is made for unsafeguarded or unmodified full-projection QRK.
