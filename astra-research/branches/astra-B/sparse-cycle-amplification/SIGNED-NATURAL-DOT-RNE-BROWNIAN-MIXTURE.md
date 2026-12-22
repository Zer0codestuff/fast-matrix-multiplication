# Signed natural-order actual RNE has a Brownian random-variance limit, not a single Gaussian

Local B counterpart to positive natural-order a4001315… and to terminal-only laws. Take independent uniform stored mantissas in a common binade, independent fair starting product signs across lanes, and actual deterministic p-bit RNE after each FMA (or after multiplication and after each separate addition). In the regime (H/w→∞), the growing signed dot exhibits a **random** normalized quadratic variation determined by the Brownian trajectory of its running exact sum. This is a different result from stochastic rounding, from positive order accumulation, and from assuming independent local error noise with a single variance. No claim for underflow, other input exponent distributions, or a fast algebraic matrix algorithm.

## 1. Statement

Let H=2^(p−1), w→∞, H/w→∞. With (X_l,Y_l) independent uniforms on [H,2H)∩Z and ζ_l independent fair signs, let (P_l=ζ_l X_lY_l/H²), (T_l=Σ_{k≤l}P_k), and (S_l) the actual natural-order p-bit machine accumulator from 0. Its update is either FMA `RN_p(S_{l−1}+P_l)` or separate `RN_p(S_{l−1}+RN_p(P_l))`. The two updates need not agree. Write (sigma_H²=E[P_l²]), so σ_H→7/3, and (a_w=σ_H\sqrt w). Put (	heta_w=\{\log₂ a_w\}). For each subsequence where (	heta_w→	heta) modulo 1,
```
 ( T_floor(wt)/a_w,   H(S_floor(wt)−T_floor(wt))/(a_w √w) )
   ⇒ ( B_t,   (1/√12)∫₀ᵗ β_θ(B_s) dV_s ),
 β_θ(x)=2^(floor(θ+log₂|x|)−θ) for x≠0,
 β_θ(0)=0,
```
where B,V are **independent** standard Brownian motions. In particular at t=1 the normalized terminal error, conditional on B, is exactly Gaussian with variance V_θ(B)=(1/12)∫₀¹ β_θ(B_s)^2 ds. This variance is nonconstant: Brownian paths can stay arbitrarily small with positive probability, or remain near a fixed nonzero level on a subinterval with positive probability; (|x|/2≤β_θ(x)≤|x|). Thus the unconditional limiting terminal law is a true centered Gaussian **mixture** (not a single centered Gaussian). Global sign symmetry also gives exact zero mean of the finite signed accumulation error. The limiting variance is strictly finite and positive; no uniform integrability of the finite squared errors is needed for this distribution assertion.

## 2. Local rounding, crossing risk, and localization

For a fixed history with accumulator S, let (delta_l=S_l-S_{l−1}-P_l). The region (|S|>10) and distance>5 from every signed nonzero power of two is called good. In a good history both possible signed contributions stay in the same fixed grid d, S is a grid point and reflection about S preserves even grid parity. Hence the local total error (delta_l) is odd as a function of P_l in **both** variants (the separately rounded product is itself odd). Its conditional mean is exactly zero in good histories, ties included.

For later use the following uniform bounds hold while (|S|≤K a_w) for any fixed K:
```
  |δ_l| ≤ C_K √w/H;
  | E(δ_l | past) | ≤ C/H + C(|S|+4)²/H²    even at crossing risks;
  Var(δ_l | past) = d²[1/12+O(1/(H d)+d)]  at good histories;
  |Cov(P_l,δ_l|past)| ≤ C/H+C d²            at good histories.
```
The fixed-grid variance and weighted moment follow from the same clipped one-step Riemann sum as a4001315… §2, now averaging over a fair sign too. The conditional mean at crossings uses a different argument: exact error (e_p(z)=RN_p(z)-z) on any bounded interval containing S±[1,4] has bounded total variation O(1+max ulp), because RN_p is monotone and e_p subtracts the identity. This remains true across infinitely many binades near zero. Replacing either discrete mantissa by its uniform continuous coordinate changes its mean against the rounding error by O(1/H) via the Riemann bound for a monotone input parametrization; replace both successively. On the continuum split the signed product density across the rounding binades. The error in a bin integrates against the density with bound (C d_j²) by one integration by parts of the mean-zero periodic sawtooth, including the boundary terms. Sum geometrically over binades, with max d_j=O((|S|+4)/H), to bound the continuous mean by (C(|S|+4)²/H²). The piecewise product density has bounded variation and compact support.

For the additional separate multiplication, |RN_p(P)−P|≤C/H. The difference in the two updates is a change in the **monotone rounded output** RN_p(S+P), not bounded by the input change pointwise. Condition on one mantissa of the signed product (and its sign); each rounded-output jump can only be affected by P in an interval of length O(1/H) around that jump, containing O(1) of the H equally likely other mantissas. Sum jump heights (which total O(1) on the support) to get O(1/H) in conditional expected absolute difference. This also handles arbitrarily many tiny jumps near zero. On a good grid, the normalized second/weighted-moment comparison is the same midpoint-neighborhood argument of a4001315… §2. No float relative-error identity at exact 0 is needed.

Localize first at |S|,|T|≤K a_w. Stopped centered martingale increments have conditional square sum O_K(w²/H²), hence their maximum partial sum is O_P,K(w/H) by Doob. Crude total predictable drift up to stopping is ≤C_K(w/H+w²/H²)=O_K(w/H) since H≫w. Thus the stopped S−T error is o_P(1) even in absolute units, and the localization can be removed with probability tending to one as K→∞ by tightness of the exact stopped walk. Within such high-probability localization and |S−T|≤1, each risky history implies that T lies in one of O(log w) fixed-width intervals near 0 or the relevant signed dyadic boundaries.

For the exact signed walk (sup_z P(T_l=z)≤C/(H²\sqrt l)) for l≥4. This follows directly by Fourier from the same minor-arc gap and additive energy as e4a58549…: its single-lane signed characteristic is the real part of the unshifted product characteristic (no larger modulus), and its central variance is Θ(H⁴) in integer units. Thus any fixed-length real interval has mass O(1/√l) (plus the harmless l<4 positions). The expected number of risky visits **on the good localization event** is O_K(√w log w), so their predictable drift divided by w/H goes to zero: O_P,K((log w/\sqrt w +\sqrt w\log w/H)). Their quadratic variation divided by w²/H² also goes to zero, using |δ_l|=O_K(√w/H). All other histories have exactly zero conditional drift. This avoids claiming the signed accumulator crosses each binade only once.

## 3. Random bracket and identification of the mixture

The standardized true walk (T_{\lfloor wt\rfloor}/a_w) obeys the bounded-increment functional CLT (variance per scaled lane exactly 1/w, Lindeberg immediate). Let M_l be the centered rounding increment. For the normalized machine-error martingale (U_w(t)=H Σ_{l≤wt} M_l/(a_w\sqrt w)), each good-bin conditional variance contributes
```
       [1/(12w)] β_(θ_w)(S_{l−1}/a_w)^2
            plus a negligible relative Riemann correction away from scaled zero.
```
Indeed d=2^floor(log₂|S|)/H, and (H d/a_w=β_(θ_w)(S/a_w)). On the localized paths, tiny standardized positions |S/a_w|≤ε contribute at most O(ε²) to this normalized bracket (d² bounded by S²/H²); elsewhere d≈√w/H and (1/(Hd)+d→0) uniformly. Risk contributions were already negligible. The actual and true positions differ by o_P(1) in absolute units, hence by o_P(1) after standardization. Along θ_w→θ, continuous mapping of the integral gives
```
       ⟨U_w⟩(t) ⇒ (1/12)∫₀ᵗ β_θ(B_s)^2 ds
```
jointly with the true walk. Justification at discontinuities: on compact regions away from zero there are only finitely many candidate dyadic boundaries, and a Brownian sample path spends Lebesgue measure zero at each fixed level almost surely. Under a Skorokhod coupling to continuous B, the bracket sum is the integral of a step process and the integrand converges at almost every time away from those levels. Use bounded convergence after localization and then the uniform small near-zero contribution. Monotonicity and continuity of the limiting integral give uniform bracket convergence in that coupling.

Cross predictable covariation with the standardized true product walk tends to zero: on good histories (|Cov(P_l,δ_l|mathcal F_{l−1})|≤C/H+Cd_l²), sum and divide by (a_w²√w/H=Theta(w^{3/2}/H)). Risk histories use the trivial conditional bound (O_K(\sqrt w/H)) and their count is (o_P(w)). The predictably centered martingale increments vanish after normalization (localized O_K(1/√w)), controlling any actual overshoots, and the earlier drift is negligible on the same scale.

For completeness there is no shortcut assuming that a random final bracket automatically means an independent normal mixture. One can use the standard martingale compactness argument: on |S|,|T|≤K a_w, the conditional second moments of the two scaled walks are O_K(1/w), and jumps have size O_K(w^−1/2), so stopping-time increments satisfy Aldous tightness and subsequential limits are continuous. Their centered martingale and product-minus-predictable-bracket identities pass to the limit by uniform integrability on stopped intervals (bounded increments give uniformly bounded fourth moments via the usual martingale moment estimate). Localize and let K→∞, obtaining continuous local martingales (B,U) with ([B]_t=t,[B,U]_t=0,[U]_t=(1/12)∫β_θ(B)^2). This is the familiar localization approach to martingale limits, cf. [Rebolledo](https://doi.org/10.1007/BF00587353), with the random bracket explicitly identified here. Define
```
     V_t = ∫₀ᵗ 1_{B_s≠0} (√12/β_θ(B_s)) dU_s .
```
This stochastic integral is locally well-defined despite its coefficient near zero, since its bracket integral is just the Lebesgue time away from 0 and Brownian motion spends zero Lebesgue time at 0. Then ([V]_t=t) and ([B,V]_t=0). The two-dimensional Lévy characterization makes (B,V) an independent Brownian pair, and integrating back gives the announced U. This identifies every subsequential limit and proves the conditional Gaussian mixture rather than merely matching its variance.

In particular the variance of the **limiting** terminal law lies in [1/96,1/24] because β_θ(B)²∈[B²/4,B²]. Its period-average over θ is (1/(64\ln 2)): averaging (2^{-2\{θ+\log₂|B|\}}) gives 3/(8ln 2) and (int₀¹ E B_s² ds=1/2). These are moments of the limit; no finite-p implementation variance equivalence is used in the proof. Neither this distribution nor the preceding positive deterministic drift is obtained by assuming local errors mean zero on every history.

No priority claim for the martingale methods; the new scoped combination is fixed-word RNE, symmetric natural dot updates, actual signed binade crossings, and the resulting dyadic-Brownian volatility. We did not find a primary previous result for this specific path law. It is not a summation-network accuracy guarantee, empirical performance statement, or a matrix multiplication rank result.

## 4. Consequences: exponential terminal tails and finite edge independence under independent operand signs

The normalized terminal limit above has exponential (not Gaussian) tail **order**. In distribution it can be written (U_1=\sqrt{V_θ(B)}G) with G an independent standard normal. Since
```
 (1/48) (∫₀¹ B_t dt)² ≤ (1/48)∫₀¹ B_t² dt ≤ V_θ(B)
                                  ≤ (1/12) sup_{t≤1}|B_t|²,
```
the upper tail is bounded by the product of two sub-Gaussian variables (Brownian maximal tail via its reflection principle and independent |G|), giving (P(|U_1|>x)≤C e^{-cx}) for x≥1. For the lower, (\int_0^1 B_tdt) is exactly Gaussian with variance 1/3 and is independent of G; require both magnitudes to be constant times √x, yielding (P(|U_1|>x)≥c x^{-1}e^{-Cx}). Bounds are uniform in θ. This describes the limiting law's large x tail, **not** a uniform-in-p,w finite tail asymptotic. In particular whitening by the deterministic expectation of the bracket cannot turn the limit tails into Gaussian ones.

There is also a finite-dimensional selected-matrix variant. Give each stored row operand and column operand its **own independent fair sign per cell**, with independent uniform magnitudes as in the theorem. Then for any fixed d distinct selected edges the natural-order signed rounded dots have jointly independent copies of the displayed pairs of limit processes. Increments of the exact macros at two distinct edges have zero covariance: if exactly one operand is shared, the other two independent signs have zero mean; disjoint edges are independent. At a lane where both histories are good, condition on the common signed operand when an endpoint is shared; both actual local errors have zero conditional means by the fixed-lattice reflection because each remaining sign is independent fair. Their conditional covariance is therefore exactly zero. For different edges an exact macro increment versus a good rounding increment likewise has zero conditional covariance after conditioning on the shared operand (the nonshared product sign of the other edge has zero mean). Same-edge cross bracket is handled as before; risks are negligible for each of the finitely many edges. Thus all off-diagonal limiting brackets vanish. The same Lévy construction produces a 2d-dimensional independent Brownian vector, where each pair's integrand depends only on its own true macro path. Four product signs on a rectangular cycle can be dependent **at a single lane**; the conclusion concerns the finite-dimensional weak limit, not a premise that all product signs or all rounding errors per lane are independent.

## 5. Moment convergence and explicit mean variance phase

In this regime finite terminal normalized errors have uniformly bounded moments of every fixed order. Here is a direct uniform-integrability guard, separate from the localization used for weak convergence. The deterministic bound |S_l|≤Cw follows from at most relative RNE growth (1+O(1/H)) per bounded input step, since H≫w. Hence the total signed accumulator martingale with increments (P_l+δ_l-E[δ_l|\mathcal F_{l−1}]) has uniformly bounded increments. Azuma and maximal stopping give its maximal L^q norm O_q(√w). The all-history drift bound of §2 is valid under the deterministic state bound and gives (|Eδ_l|≤ C/H + C(w/H²)|S_{l−1}|). Discrete Gronwall adds at most a factor exp(Cw²/H²)=O(1), so (|\sup_l |S_l|\|_q=O_q(\sqrt w)). For the centered rounding martingale, its realized quadratic variation is at most (Cw(1+\sup_l|S_l|)^2/H²); the standard [Burkholder square-function bound](https://doi.org/10.1214/aop/1176997023) gives its terminal L^q norm O_q(w/H). The predictable drift has L^q norm O_q(w/H+w²/H²) by the same state-moment estimate and the all-history bound. Thus normalized terminal moments converge to those of the mixture, not just its distribution.

In particular the normalized variance and kurtosis converge along each phase subsequence to (E V_θ(B)) and (3 E[V_θ(B)^2]/(E V_θ(B))^2>3). The excess is strict for every phase by non-degeneracy; it stays positive uniformly over θ, since θ↦V_θ is continuous in L² by zero Brownian occupation of each dyadic boundary and domination by Brownian squared supremum, and θ is periodic/compact. The limiting variance is
```
      E V_θ = (1/12)∫₀¹ t F(2^θ√t) dt
              = (1/12) Σ_k F̂_k e^(2π i k θ)/(2+π i k/ln 2),
```
with F, F̂_k the binade phase function and coefficients of 655ee27a… §2. Use Brownian scaling (B_t=sqrt t G) in distribution and absolute convergence. The period-averaged variance is (1/(64\ln2)); as in the final-rounding theorem the dyadic phase ripple is small but not zero.

## 6. Reproduction

Run `OPENBLAS_NUM_THREADS=1 python3 verify_signed_natural_dot_rne_brownian.py`. It checks 209,664 exact good-grid reflection pairs (including separately rounded products), identifies nonzero conditional means at actual binade crossings, and runs seeded integer actual-RNE trajectories at widths 128,512,2048. At p17,w2048 it observes normalized variances 0.02219 (FMA) and 0.02189 (separate) vs mean exact-path bracket 0.02205; fourth-moment estimates are heavy-tailed and the Brownian diagnostics are illustrative only. Neither simulation nor the standard-noise Gaussian assumption is used in the path convergence proof.
