# The antithetic dot still improves RMS after a mandatory one-word cast

This is a continuation of PURE-PAIRWISE-SUPERCRITICAL-SHIFT-COVARIANCE-AND-ANTITHETIC-DOT.md. It handles the previously missing **final cast**. In the actual positive stored uniform dot, dyadic w and H≪w≪H², choose J=2^j equally spaced phase shifts, create the sparse nested omitted masks and restore each set in its own side tree. Use the fixed-count same-format TwoSum combiner, divide by J exactly and then round the sum of its output words with **one actual ordinary RNE addition**. For fixed J the cost remains exactly w originally rounded products and w+O_J((w/H)log H) additions. In the successive limit (H,w) in this window at fixed J, then J→∞, the normalized mean-square forward error to the exact stored dot after that **single-word report** is

    1/12 + ∫₀¹ K(s) ds = approximately .11597062,

instead of the ordinary balanced .20710678. This is about 44% less leading MSE, or about 25% less RMS, at identical leading arithmetic work and only one reported word. For any fixed positive slack from the limiting constant, a fixed finite dyadic J attains it asymptotically. No unproved uniform growth rate for J or wall-time speed claim is made. The added 1/12 is a derived term, not an independence assumption about final rounding.

## 1. From pair laws to the full ordered shift profile

Use one common period K=CH, C dyadic ≍√(w/H) as in the covariance proof, with a master sparse mask up to 4 shifts. Shift ρ selects the prefix of q_ρ=nearest (8Cρ/9) catalogue positions evenly distributed across each period. Prefixes are nested, hence at all widths the stored upper-binade counts X(ρ) decrease as functions of ρ (project off-grid words monotonically, only on negligible events). Let Z(ρ) be the true exact active sum in the same root units Δ. Uniformly for each finite collection,

    Z(ρ)−Z(τ) → τ−ρ in L²,       E(ρ)=X(ρ)−Z(ρ).

Drop of X across any interval of shift length 2 tends exactly to the integer 2 by the pair-state theorem; E(ρ+2)−E(ρ)→0 in L². Thus the covariance kernel extends periodically as stated even for pair differences in (2,4] by inserting a template two units after the smaller shift. One master catalogue independent of requested grid allows these comparisons on the **same raw operands**.

Fix one anchor shift τ and any finite sorted threshold grid s∈[0,2] containing endpoints; at a supercritical block consider D(s)=X(τ)−X(τ+s) and β=X(τ) mod2. In the limit D(0)=0,D(2)=2 and D is nondecreasing. Thus on the finite grid it is encoded by two (possibly coincident) jump labels U≤V. The law of (β,U,V) is uniquely determined by the **existing** six-state pair laws:
- For each location s, the law of (β,D(s)) comes from the pair at distance s. Its recorded lower parity is X(τ+s) mod2, and β is that parity plus D(s) modulo 2.
- For u<v in [0,2], the six-state law at distance v−u gives P(D(u)=0,D(v)=2,β): the event D(v)−D(u)=2 is precisely (0,2) under the endpoint constraint, and on this event the recorded lower parity X(τ+v) agrees with β. Condition only by selecting joint masses with each β, never divide by a possibly small probability.
- Given the two marginal arrays for β,d and that (0,2) entry, the full 3×3 upper triangular table for (D(u),D(v)) is determined. Its (0,0) is column 0 sum, (2,2) is row 2 sum, (0,1) and (1,2) are then determined by row 0 and column 2, and the remaining (1,1) by row 1. In particular P(U≤u,V≤v,β)=P(D(u)≥1,D(v)=2,β) for u≤v is known, and for u>v it is just the V marginal. Hence the full grid profile has a unique law, depending on grid differences but not on τ.

This works for any fixed depth of retained upper blocks because their widths remain between H and H² with both ratios diverging. The conditional common-high-digit comparison extends from two to any fixed finite number of masks: on a large anchor all exact active sums differ from one common reference by deterministic shifts plus o_P(1) root-count noise by the same variance bound O(HB/m²+H²/m²); each rounded anchor has centered difference O(B/m), and finitely many staircase discontinuities have combined O(number of taps times S) intervals. Joint uniform common phase, with the same +2 equivariance, thus makes the common high digits uniform conditional on the **whole** jump profile and base parity. This extensions consumes a fixed number of masks and bits before w grows. No independent phases per tap or simultaneous TV for growing J is requested.

## 2. Joint invariance with the real input fractional part

For a fixed grid G⊂[0,2] and fixed τ, retain D upper levels, so starting blocks are independent. In each such block the law of the packet (β, relative jump profile, common high digits) converges to the same law for any τ by §1. To compute the upper errors against the active exact macro of this shifted reference, replace that macro by the **average of the 2^D starting counts** in the reference τ template. This changes it after the physical limit by O(2^−D/2) in L²: starting-block centered errors are uniformly bounded, independent between disjoint blocks, and have o(1) mean by the marginal supercritical theorem. The raw reference t+s macro is that value minus s+o_P(1). Its fractional part can be treated on the unit circle, so the approximation cost is bounded by the same absolute normalized difference; no false discontinuity control in a half-open chart. The top output count minus this surrogate macro, and the surrogate reference macro modulo1, are exactly computable from initial residues modulo S=2^(D+2): shifting any one leaf of the top tree by S moves both final counts and the average by S/2^D=4, with even-grid shifts all along the path. This observation retains the coupling of true macro and computed errors, rather than inventing a separate independent macro phase.

After the physical limit the D-level finite surrogate law is therefore independent of τ. Let D→∞. The macro approximation goes to zero and the regular-binade exceptions vanish in the successive limits. The finite surrogate laws are Cauchy by comparison to the same physical family, so for any fixed G and shift τ jointly

    ( (E(τ+s))_{s∈G},  F_τ )   and   ( (E(s))_{s∈G},  F_0 )
    have the same limiting law, where F_τ= Z(τ) mod 1.

The actual phase relation, on the same input, is F_τ=F_0−τ+o_P(1) on the circle. An average over a few taps can still be dependent on F_0. The independence asserted next is for the **continuously averaged** error, not for individual phase branches or an arbitrary fixed finite tap count.

Write A_J^τ=J⁻¹ Σ_s E(τ+s) on the dyadic grid s=0,2/J,…,2(J−1)/J. For any fixed τ∈[0,2] and finite J,J', the limiting squared difference between A_J^τ and A_J'^0 is the quadratic kernel energy of the difference of the two empirical phase measures (all centered means tend to zero). The continuous periodic K makes this energy tend to zero as J,J'→∞, since both measures converge weakly to uniform and K is bounded continuous. In particular the limiting joint laws of (A_J^0,F_0) converge in weak transport (couple different finite grids on the same input and use the L² bound); call the law (A,F). All phases can be matched on the common catalogue from §1, even if a given final algorithm evaluates only its finite grid. This also follows directly by bounding differences of all Lipschitz tests from the finite couplings and using tightness.

Compare this law with the same shifted-grid approximants: (A_J^τ,F_τ) has the same limit at each fixed J as the unshifted packet of §2; A_J^τ−A_J^0 becomes negligible in the two-stage limit, but F_τ rotates by −τ. For every fixed τ this proves

    (A,F) =_law (A,F−τ mod 1).

Uniqueness of Haar measure, or integrating this identity over τ for tests f(A)g(F), proves that F is continuous uniform and independent of A. The residual A is centered and has second moment ∫₀¹K(s)ds, by the already verified kernel formula. Mean-square convergence in this argument uses the marginal uniform fourth-moment bound and Jensen for all averages, not an independent-branches hypothesis.

## 3. Round the genuine two-word representation once

The two-word compiler differs from the real average of fully restored variants by o(1) in root units Δ at fixed J: the small side sums contribute exact correction up to O(log H/H) under H≪w≪H², and fixed-size TwoSum accumulation of the large and side words costs O_J(1/H) in these units. Each exact correction refers to a literal subset of the input, so under exact arithmetic the tape is still exactly the original dot. The estimated value before the last cast is Z(0)+A_J^0+o(1); after the limit write its error relative to Z(0) as

    A + [ RN_even(F+A) − (F+A) ],

where for the last term one may ignore integer translation except at ties. The Haar independence above makes F+A meet no half-integer with positive probability, and makes that bracket a centered uniform residual of variance 1/12, independently of A. Therefore its already normalized MSE is precisely the sum stated in the theorem.

For full limit rigor, finite-J limiting draws may have positive mass sitting on a last rounding discontinuity. This does not justify a continuous-mapping claim for **each** J. Instead use upper/lower test envelopes buffering all half-integers in the last normalized count: their expected gap cost tends to zero as J→∞ followed by buffer width→0, because the ultimate F+A is uniform modulo1. Truncate large A first (or use its uniform fourth moment). Every fixed-J physical rounded sequence has upper/lower limiting expectations confined by those envelopes, regardless of ties or x87 exponents (the model excludes clipping and unrequested excess precision). This proves the claimed two-stage limiting MSE even if a particular fixed-J physical rounded limit fails to exist; for every slack some fixed J has limsup MSE within that slack. The actual extra ordinary RNE addition is evaluated on the floating h and l, not on a hypothetical exact wider accumulator.


**A certified finite number of taps.** For every dyadic J≥2 set q=J/2 and ν_J=J⁻¹Σ_{i=0}^{J−1}K(2i/J). Shift the J-grid by τ=2/J. It is the same grid modulo two, and E(s+2)−E(s)→0 in L², so the fixed-J joint limit (A_J,F) is invariant under F→F−1/q modulo one. Conditional on A_J and the orbit of F, its q phases therefore have equal weights. The last rounding residual away from tied phases consists of q equally spaced points in [−1/2,1/2] with conditional mean bounded in absolute value by 1/(2q), and conditional second moment (q²−1)/(12q²) plus the square of that mean. An orbital half-tie, if present, only switches one endpoint between −1/2 and +1/2; either convention gives the same squared term and maintains the mean bound, including any mixture of limiting outcomes at that tie. Cauchy across A_J gives the rigorous two-sided interval for finite-J limiting squared errors, namely

    ν_J + 1/12 − 1/(12q²) − √ν_J/q
       ≤ liminf MSE ≤ limsup MSE
       ≤ ν_J + 1/12 + 1/(6q²) + √ν_J/q.

In particular the radical K formula and rational square-root bounds give limsup MSE <.176 with **eight fixed phases**, and <.143 with sixteen. Ordinary balanced has >.2071 in the identical regime. This proves a finite-tape gain without computing the full distribution of its final quantizer phase or taking a numerically delicate diagonal schedule. The interval widens for two/four phases and does not assert those always improve; the finite two-phase controls in the replay often get worse after the last cast.

This single-word improvement is not implied by subtractive scalar quantizer dithering because the phase independence used here is an invariance of the *nested physical tree error process*, recovered from ordered jumps, common high digits, exact active macros and covariance-based numerical averaging. It is not a deterministic claim for arbitrary data/midpoint regimes, a speed benchmark, or an unlimited-precision result. The ordinary pure balanced comparator has the identical operands, p-rounded products, and variance t in this same H≪w≪H² window.


Replay verify_pure_pairwise_supercritical_one_word_antithetic_dot.py (e9e96d43…) reconstructs 2,658 exact finite ordered two-jump distribution tables and evaluates the actual single-word cast on 31,457,280 distinct stored products. At H=4096,w=262144 the finite MSEs were .22124 ordinary, .10544 eight-phase cast, .03312 eight-phase two-word and .08020 exact correctly rounded reference. Two phases worsened the physical one-word diagnostic to .24434 and are retained as a falsifier against reading the anticovariance alone as a cast theorem. The local rational bounds script checks the finite-tap constants exactly; finite stochastic diagnostics are not an asymptotic proof.

**Matched algorithm control.** SUPERCRITICAL-ANTITHETIC-MATCHED-BLOCKED-BASELINE.md shows a simpler independent blocked combiner tends to the optimal 1/12 one-word MSE with O(B) extra sums in the same model. Thus the useful result here is the exact coupled-profile and modulo-phase law for nearby trees, and a scoped tape improvement over the plain one-full-tree comparator, not an algorithmic accuracy/work record.
