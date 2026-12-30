# Sharp smooth calibration under revealed nearly stationary Bernoulli means

**Theorem.** In horizon T≥1, let q_t be revealed before the forecast p_t∈[0,1] and let the binary outcome X_t have conditional mean q_t given the entire information just before the outcome (including the forecast). Assume |q_t−1/2|≤Δ, 0≤Δ≤1/4, pathwise. Then the optimal worst-case expected terminal smooth calibration error is

    Θ(log(2T) + Δ √T).

All rates unnormalized, natural log, absolute implicit constants. The deterministic upper strategy is uniform over all predictable q, knows T but need not know Δ. For the lower it suffices to use two explicitly specified probability laws independent of the forecasting algorithm: fair iid bits and one always-noisy stopped-drift law. The forecaster may know the entire law, observe q_t before predicting, and use independent randomization. Thus the same rate holds when the law is pre-announced. The drift law has conditional variance always ≥3/16 and |q_{t+1}−q_t|≤Δ/(ceil(√T)+1); it also forces a running-max lower of order Δ√T with absolute constant probability.

## 1. Definitions and direct prior

C_t= sup over f:[0,1]→[-1,1] of Lipschitz constant at most one, of Σ_{i≤t} f(p_i)(X_i−p_i). In particular C_t≥|S_t|, where S_t is the sum of residuals, and C_t≥A_t=Σ_{i≤t}(1/2−p_i)(X_i−p_i). Work on the actual prediction information filtration; independent private random seeds may be revealed at the start for the stated lower laws.

Qiao–Zheng, COLT 2024, [paper](https://proceedings.mlr.press/v247/qiao24a/qiao24a.pdf), Prop.4 and Lemma21, obtain O(log^{3/2} T) expected calibration distance for fair iid bits through an O(log^{3/2} T) smooth-calibration construction; their general lower uses stopping the fair-bit source and then deterministic outputs. Our fair-iid result is for smooth calibration (not the same explicit distance construction). Ji–Gu, [arXiv:2611.16097v2](https://arxiv.org/html/2611.16097v2), Thms4.1/4.2, already prove sharp Θ(√T) ordinary adaptive and oblivious smooth calibration. Their adaptive construction reacts to cumulative forecast residual and their oblivious construction simulates the particular learner's conditional mean prediction on histories. Neither ordinary rate is a novelty claim here. Our distinction is a universal forecast-independent law with every conditional probability in a shrinking band and these probabilities disclosed, plus a matching uniform upper at every band width including zero. Haghtalab–Qiao–Yang–Zhao, NeurIPS 2024, [Truthfulness of Calibration Measures](https://papers.neurips.cc/paper_files/paper/2024/file/d4cbcae8cfc8aa3ae897a1296e4e0cac-Paper-Conference.pdf), study known conditional probabilities and untruthfulness, with a different subsampled calibration measure; the bridge here is deliberately not truthful. Noarov, [arXiv:2612.31356v1](https://arxiv.org/html/2612.31356v1), Dec18, concerns strict unbinned calibration and an exogenous mean-vector model, not our causal revealed-band game. Searches Dec30 for fair-bits logarithmic smooth-calibration lower, revealed conditional-mean variation band, martingale bridge and GitHub did not locate an equal-scope theorem. No empirical model-calibration, hardware or strict unbinned ECE claim.

## 2. Upper bound: clipped-by-stopping bridge and threshold martingales

Write ε_t=X_t−q_t and δ_t=p_t−q_t. For fixed T define the ideal predictable bridge d_t=Σ_{i<t} ε_i/(T−i), m_t=T−t+1. Until the first time s with |d_s|>1/4, use δ_t=d_t; from s onward use δ_t=0. Forecasts are valid because q_t∈[1/4,3/4]. No forecasting-policy dependence assumption on q is needed if the conditional innovation property holds.

Before the stop, the residual recursion S_t=S_{t−1}+ε_t−d_t gives S_{t−1}=m_t d_t by induction: d_{t+1}=d_t+ε_t/(m_t−1) for t<T. If no stop, S_T=ε_T. At a stop, s>1 and |d_s|≤1/4+1/m_s since the previous d was within the threshold. Thus |S_T|≤(5/4)m_s+1; the later δ are zero. On every path |δ_t|≤|d_t|.

Conditional Hoeffding's lemma applies to ε_i on its predictable interval of length one. Iterating conditional mgf bounds and using Σ_{j≥m}j^{−2}≤2/m gives P(|d_t|≥z)≤2 exp(−m_t z²) for z>0. This holds even after a stop because ideal d continues to be defined from the actual innovations. Consequently the probability of stopping with at least m rounds remaining is ≤Σ_{j≥m}2 exp(−j/16)=O(exp(−m/16)). The expected remaining length at stopping (zero on no stop) is O(1), so E|S_T|=O(1). Tail integration also gives E|δ_t|≤O(m_t^{−1/2}) and Eδ_t²≤O(m_t^{−1}); hence EΣ|δ_t|=O(√T), EΣδ_t²=O(log(2T)).

For every admissible f, split its score as f(1/2)S_T plus
    Σ [f(p_t)−f(1/2)] ε_t − Σ [f(p_t)−f(1/2)] δ_t.
The absolute value of the last sum is ≤ΔΣ|δ_t|+Σδ_t². For the innovation term, use absolute continuity of every Lipschitz f. Put h_t(u)=1_{1/2<u≤p_t}−1_{p_t<u≤1/2}. Then the supremum of the innovation term is at most ∫_0^1 |Σ h_t(u) ε_t| du because |f'|≤1 almost everywhere. Each h_t is predictable, mixed-time terms vanish by conditional centering. With E[ε_t² | pre-outcome info]≤1/4, Cauchy and Tonelli give the bound in expectation (1/2) ∫_0^1 sqrt(Σ_t P(h_t(u)≠0)) du.
For |u−1/2|≤Δ, this is at most Δ√T. A point outside the band at distance z>0 can have nonzero h_t only if |δ_t|≥z. Therefore the sum of probabilities is ≤min(T,Σ_{m=1}^T 2e^{−mz²})≤min(T,2/z²), using e^{z²}−1≥z². The two exterior integrals are O(log(2T)), by splitting z at 1/√T, with the short intervals contributing O(1). Summing establishes the asserted uniform deterministic upper, including Δ=0.

## 3. Forecast-independent stopped drift lower, including running maximum

Let R=ceil(√T), λ=Δ/(R+1). For Δ>0 set Z_0=0 and q_t=1/2+λZ_{t−1}. Conditional on past binary outcomes generate X_t as Bernoulli(q_t). Let I_t indicate no earlier crossing |Z|≥R. Set Z_t=Z_{t−1}+I_t ε_t; after crossing freeze Z forever but **continue** generating noisy outcomes with the frozen q. All |Z_t|≤R+1, so q remains in the band; also each mean step changes by at most λ. This is a single explicit joint law on outcome tapes, independent of the learner; it is not conditional independence given its entire realized q-vector. Its noisy final tail is not an adaptive deterministic stopping output.

For any stopping time τ≤T in the joint filtration, put Y_τ=Σ_{t≤τ} ε_t, D_τ=Σ_{t≤τ}δ_t and S_τ=Y_τ−D_τ. The stopped martingale orthogonality identity is E[Z_τ Y_τ]=E[Z_τ²], since both are sums of predictable stopped martingale differences and I_t²=I_t. Also E[Z_τ D_τ] = E Σ_{t≤τ} Z_{t−1} δ_t. Indeed 1_{t≤τ}δ_t is predictable and on that event the conditional expectation of Z_τ given the pre-outcome filtration equals Z_{t−1}, by optional sampling for the bounded martingale stopped at τ. Expanding A_τ, all terms linear in ε_t and predictable coefficients vanish, giving
    E A_τ = E Σ_{t≤τ} δ_t² + λ E Z_τ² − λ E[Z_τ S_τ].
As λ|Z_τ|≤Δ and M_τ=max(|S_τ|,A_τ)≥0, this implies
    (1+Δ) E M_τ ≥ λ E Z_τ².                 (1)

At τ=T, E Z_T²=E Σ I_t q_t(1−q_t)≤T/4. Since the state freezes at any crossing, the probability of any crossing by T is at most T/(4R²)≤1/4. On no crossing all T rounds remain active, and q_t(1−q_t)≥3/16. Thus E Z_T²≥9T/64. As R+1≤3√T and 1+Δ≤5/4, E C_T≥(3/80)Δ√T by (1).

For running maximum write B=Δ√T. If B≤100, before the first outcome any forecast has probability at least 1/2 of |S_1|≥1/2≥B/200, because q_1=1/2. If B>100 define τ to be the first time M_t≥B/200 or T if none. Suppose hitting probability ≤1/4. With probability at least 1/2 neither a state crossing nor a hit occurs by T, so all rounds are active and τ=T on that event. Hence E Z_τ²≥3T/32. Formula (1) gives E M_τ≥B/40. But M increases by at most one per step (each of its defining additive scores does), so M_τ≤B/200+1 < B/40, a contradiction. Thus P(max_{t≤T} C_t≥B/200)≥1/4. This uses a learner-dependent stopping time only in the proof, not in the outcome law.

## 4. Logarithmic lower already for known fair iid bits

Now q_t=1/2, so the ε_i are independent fair ±1/2, also independent of the learner's seed. Define R_0=E|S_T| and E_0=EΣδ_t². We have E C_T≥max(R_0,E_0): the second follows by taking the affine test A_T and conditioning every innovation. For any strategy, R_0≥1/2 by conditioning just before X_T (the two possible S_T differ by one).

For i<t let a_{t,i}=4E[δ_t ε_i]. Orthogonality of innovations in L2, each with squared norm 1/4, yields E_0≥(1/4)Σ_tΣ_{i<t}a_{t,i}². Let c_i=Σ_{t>i} a_{t,i}=1−4E[S_T ε_i], using δ_t orthogonal to ε_i for t≤i. Cauchy for the T−i future coefficients yields
    E_0 ≥ (1/4) Σ_{i=1}^{T−1} c_i²/(T−i).       (2)
This bound holds for every randomized strategy, without assuming δ linear in innovations.

If R_0≥T^{1/8}, we already have Ω(log(2T)); the positive ratio T^{1/8}/log(2T) has a positive infimum. Otherwise R_0<T^{1/8}. For disjoint dyadic blocks B_m={T−2m+1,...,T−m} with m=2^j and √T≤m≤T/2, let U_m=Σ_{i∈B_m} ε_i. Then Σ_{i∈B_m}c_i=m−4E[S_T U_m]. Hoeffding for independent fair innovations gives P(|U_m|>2√(m log(2T)))≤2(2T)^{-8}. As |S_T|≤T and |U_m|≤m/2,
    |E S_T U_m| ≤ 2 R_0 √(m log(2T)) + T m (2T)^{-8}.
Dividing by m, the first bound is at most 2T^{−1/8}√log(2T) and second tends to zero. Uniformly for sufficiently large T this is ≤1/8. Hence Σ_{B_m}c_i≥m/2. Weighted Cauchy gives
    Σ_{B_m} c_i²/(T−i) ≥ (m/2)²/(Σ_{B_m}(T−i)) ≥ 1/8.
There are Ω(log T) disjoint such blocks. Equation (2) gives E_0≥Ω(log T). The finitely bounded horizon regime is covered by R_0≥1/2. This proves Ω(log(2T)) on a single known stationary law. Combining Sections 2–4 (max of the two lower bounds dominates half their sum) proves the theorem, with constants simultaneous over all T and Δ.

## 5. Reproducible finite controls

verify.py exhausts small rational probability trees and deterministic history-dependent controls; it checks exact variance, martingale covariance, stopped affine-test identities, prediction bounds, bridge recursion and moments/threshold identities, and the L2 innovation projection inequality for fair bits. All finite arithmetic uses fractions. These controls check algebra and explicit probabilities, not replace the asymptotic argument. No stochastic simulation or actual model benchmarking; source is mathematical only.

Run: bash replay.sh
