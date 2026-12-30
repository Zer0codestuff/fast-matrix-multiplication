# The universal finite-poset isotonic prediction minimax conjecture

**Theorem (Wang's order-polynomial minimax conjecture).** Let P be any nonempty finite poset and T≥1. In abstract online isotonic scalar prediction with adversarially chosen points of P (repeated points allowed), the squared-loss minimax regret is, with absolute constants independent of P,T,

    R*_T(P) = Θ(min{T, Ψ_P(T)}),
    Ψ_P(T) = inf_{K≥1 integer} [2 log Ω(P,K+1) + T/(4K²)],

where Ω(P,K+1) counts order-preserving maps P→{0,...,K}. The characterization also holds, with the appropriate loss-dependent constants, for the curved losses and entropic loss in Wang's Theorem 2. The lower is an oblivious probability law on point/outcome sequences and uses only actual isotonic comparators. No polynomial-time upper, numerical regression solver, distinct-query minimax theorem, model calibration application, or measured hardware claim.

This resolves the full information-theoretic conjecture in §6 of Sichen Wang, [The Minimax Rate of Online Isotonic Regression on Product Orders, NeurIPS 2026](https://sichenwang.com/publications/online-isotonic-regression/paper.pdf) (p.10). The separate question of attaining the rate in polynomial time for arbitrary finite P remains open here.

## 1. Prior and setup

At each t a point x_t∈P is revealed, the learner predicts a_t∈[0,1], and outcome y_t∈[0,1] is revealed. Loss is (a_t−y_t)². The benchmark minimizes cumulative loss over all order-preserving f:P→[0,1]. Minimax permits randomized learners and oblivious/adaptive adversaries; a fixed oblivious law proving an expected lower uniformly over learners suffices.

Wang's Theorem 1 and equation (2) already give the universal upper Ψ_P(T), and the trivial upper T. Theorem 2 matches it on fixed-dimensional product grids, Appendix I on chains, and Prop.67 on posets of height at most two. The paper explicitly leaves the arbitrary-poset equality open in §6; its two lower mechanisms (Appendix K.1, Lemmas59–60) do not cover general order entropy in every regime. We take its upper as prior. The classical central-element theorem of Nathan Linial and Michael Saks, [Every poset has a central element, JCTA 40(2), 195–210, 1985](https://doi.org/10.1016/0097-3165(85)90087-1), states that every nonempty finite poset has an element whose fraction of containing order ideals lies in [δ,1−δ], with δ≥(3−log₂5)/4>1/8; see also [institutional record](https://cris.huji.ac.il/en/publications/every-poset-has-a-central-element/). We use this theorem, not the different linear-extension balancing theorem. Our new lower couples its successive exact ideal slices with an entropy accounting of noisy scalar observations. Direct searches Dec30 for isotonic Linial–Saks central ideal, order-polynomial conjecture lower and current arXiv/GitHub/2025–26 found no equal-scope resolution.

## 2. Uniform grid maps conditional on exact coordinates

Fix K≥1, H=log Ω(P,K+1), natural log. Draw a uniform order-preserving integer map g:P→{0,...,K}, and use the actual isotonic comparator f(x)=1/4+g(x)/(2K). It is convenient to identify g with an order ideal of the product Q=P^op×[K], where P^op reverses the order on P and [K]={1,...,K} has its ordinary order: I_g={(x,j):1≤j≤g(x)}. Inclusion downwards in Q is exactly the joint threshold and isotonic condition. This is a bijection.

After any set of exact coordinate values g(x)=b has been pinned, declare the corresponding cells j≤b forced present, j>b forced absent. Take the down-closure D of the forced-present cells and the up-closure U of the forced-absent cells. Pin consistency implies D∩U=∅. Feasible ideals are exactly D∪J with J any ideal of the induced subposet Q'=Q\(D∪U). Indeed in Q, every predecessor of a point in J either lies in D or in Q' (never U, an upset), and the forced values are respected. Conversely any feasible I restricts to an ideal of Q', and equals D∪(I∩Q'). Thus the conditional feasible maps are uniform ideals of Q' if the prior maps are uniform and we condition on just the exact pins.

When there is more than one feasible map, Q' is nonempty. Use the Linial–Saks theorem on Q' to choose a cell (x,j) with membership probability in [1/8,7/8]. Break ties by an arbitrary fixed lexicographic enumeration. The integer variable B=g(x) under the uniform feasible-map law has a threshold bit 1{B≥j} of probability in this interval. Therefore its entropy H(B)≥h(1/8)≥3/16, where h is binary entropy in nats: the contribution at 1/8 alone is (3/8)ln 2≥3/16, and concavity/symmetry of h bounds the minimum on the interval.

## 3. One noisy coordinate block consumes entropy at squared-loss cost

For any distribution of B on {0,...,K}, put p=1/4+B/(2K). Generate n=256 K² independent Bernoulli(p) labels. Predict at coordinate x repeatedly, with the same unknown p. The learner may have arbitrary side information independent of B conditional on the specified prior, and receive all labels sequentially. In this block the comparator's mean is p on every round.

Let Y^n denote its labels and E_i the information just before the i-th prediction including prior labels and independent learner randomness. Given p and E_i, the expected squared-loss excess over p is (a_i−p)², hence its expectation is at least E Var(p|E_i). Write q_i=E[p|E_i] ∈[1/4,3/4]. Then

    I(B;Y_i | E_i) = E KL(Ber(p)||Ber(q_i))
                  ≤ (16/3) E (p−q_i)²,

using KL(Ber(p)||Ber(q))≤(p−q)²/[q(1−q)] by log u≤u−1. For the information chain rule, E_i may be replaced by the prior labels and fixed side information plus the independent fresh learner seed: learner predictions add no information. Summing yields expected block excess ≥(3/16) I(B;Y^n).

To control posterior entropy without a dependence on K, let M be the nearest integer to 2K(mean(Y)−1/4), clipped to [0,K]. For every r≥1 integer, Hoeffding's inequality conditional on B gives

    P(|B−M|≥r) ≤ 2 exp[−128(r−1/2)²] ≤ 2 exp(−32r),

since (r−1/2)²≥r/4 for r≥1. Hence E|B−M|≤2/(e^32−1). For integer error E=B−M, compare its law to q(e)=exp(−10|e|)/Z over all integers; Z=1+2/(e^10−1). Nonnegativity of KL implies

    H(B|Y^n) = H(E|Y^n) ≤ H(E)
              ≤ log Z + 10 E|E|
              ≤ 2/(e^10−1) + 20/(e^32−1) < 1/100.

The final bound is elementary already using e>2. In particular for the balanced-coordinate choice of §2, H(B)≥3/16 gives I(B;Y^n)≥H(B)/2. Expected block squared-loss excess is therefore at least (3/32) H(B). This works for arbitrary integer priors on that coordinate, not just independent fair bits. No entropy estimate of a continuous quantity is required.

## 4. Adaptive pins as a prior-generated oblivious tape

Use B0=floor(T/(256K²)) potential full blocks. Generate hidden g uniformly at the start. In each active block choose the coordinate by the deterministic rule of §2 using the *exact pinned means from earlier blocks*, generate n=256K² independent noisy labels with mean f(x), and then give the learner the exact value g(x) for free. This revelation strengthens the learner, so a lower in this enriched information protocol is also a lower when the learner does not receive it. After every block the pins incorporate that exact value. Stop making new pins when the feasible map is unique or the prescribed B0 blocks have elapsed. Pad any remaining rounds with a fixed coordinate and independent Bernoulli labels with the same comparator mean. Their expected comparator-relative regret is nonnegative.

The complete point/outcome tape (and auxiliary revelation values) can be drawn in advance: coordinates depend only on hidden g through the previous canonical pins, and labels on the predetermined means, never on a learner's predictions or its randomness. This is an oblivious law in the paper's sense, even though its generation uses successive pins.

Conditional on earlier pins and all earlier labels, the remaining g is uniform over its feasible maps: the likelihood of earlier responses depends only on the already pinned coordinate values, and the canonical coordinate choices are functions only of those pins. Private learner randomization adds no information. Thus §2 applies at every active block, and §3 applies conditional on all observations prior to it. Later exact pins are not disclosed before their blocks.

Write N_j for the number of feasible maps after j blocks, keeping N_j=1 once unique. For an active block the distribution of B among these maps has mass equal to the relative count of maps with its exact value. Consequently

    E[log(N_{j−1}/N_j) | past] = H(B | previous pins and history).

For inactive blocks both sides zero. This uses exact feasible-map counts, not noisy posterior counts after discarding observations: the exact pin in fact makes the conditional posterior uniform, as just proved. Sum the conditional expected block regret ≥(3/32)H(B). Then total expected regret relative to f is at least (3/32) E log(N_0/N_{B0}); all future padding is nonnegative in expectation. Actual hindsight best loss is pathwise no larger than f's loss.

If the probability that the map is unique by B0 is at least 1/2, E log(N_0/N_{B0})≥H/2. Otherwise with probability >1/2 all B0 blocks are active, so the sum of expected block entropies is ≥(3/16) B0/2. In either case

    R*_T(P) ≥ c min{H_P(K), floor(T/(256 K²))}          (1)

for an absolute c>0, for every K. The proof does not assume the poset graded, rectangular, bounded-dimensional, or a decomposition into independent blocks.

## 5. Exact universal envelope

Let K0 be the smallest positive integer with H_P(K0)≥T/K0². It exists since constant integer maps give Ω(P,K+1)≥K+1. If K0=1 then min(T,Ψ_P(T))≤T=T/K0². If K0≥2, minimality and the prior definition of Ψ imply

    Ψ_P(T) ≤ 2 H_P(K0−1) + T/[4(K0−1)²]
           ≤ (9/4) T/(K0−1)² ≤ 9 T/K0².

If T/K0²≥512, floor(T/(256K0²))≥T/(512K0²), and H_P(K0)≥T/K0², so (1) gives a constant times the envelope. If T/K0²<512, the envelope is at most 4608. There is always a constant lower: choose the constant comparator mean p=1/4 or 3/4 equiprobably, query a fixed point on all T rounds with independent Bernoulli(p) outcomes. The first prediction incurs expected comparator-relative squared loss at least Var(p)=1/16, and later expected excess is nonnegative. Thus even this bounded regime satisfies the same order lower with a universal small constant. Combining all cases with Wang's Thm1 and trivial T upper proves the conjecture.

Wang defines curved losses with the properties for Thm1 (convex, smooth, exp-concave), boundedness, and α-strong properness on p∈[1/4,3/4]: E_{Y∼Ber(p)}[ℓ(a,Y)−ℓ(p,Y)]≥α(a−p)² for every a∈[0,1]. Our lower uses exactly this p range, so all squared-loss comparator-relative inequalities hold multiplied by α. The same applies to the log loss, whose expected Bernoulli excess is KL and at least 2(a−p)². The corresponding upper bounds are Wang Thm1 and Thm55, plus ΛT or T log 2 respectively. Their positive coefficient pairs differ by fixed multiplicative factors from Ψ_P(T); thus the full information-theoretic envelope holds for the entire named loss family. This is not a new upper or efficient realization; the distinct-query problem and polynomial-time general-poset question are not solved by this proof.

## 6. Exact controls

verify.py enumerates all naturally labeled posets up to four vertices, integer monotone maps for small K, exact consistent pin fibers, their bijections to free induced-poset ideals, exact central-threshold counts, rational posterior identities after pinning all possible coordinate values and short success counts, rational variance/KL majorant algebra, and integer/constant balancing inequalities. This is finite mathematical verification only; the general theorem is the proof, not a sampled experiment.

Run bash replay.sh.
