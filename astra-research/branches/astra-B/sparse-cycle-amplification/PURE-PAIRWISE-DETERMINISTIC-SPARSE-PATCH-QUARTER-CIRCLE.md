# A deterministic sparse midpoint patch produces an iid spectral limit in a subcritical window

Use the single-active-subtree, first-pair mask of 7784b0df… §4, with ordinary positive uniform-mantissa products. The subcritical regime is H→∞, λ=H/√w→0. Choose activation size 64H²·2^j with j→∞, sufficient active width fitting in w as there, and square output n→∞ so that

    log n=o(φ^j),         n λ²→0.                          (1)

Here φ is the golden ratio. These include genuine simultaneous growing dimensions, but not a claim for square multiplication with n=w. Let p be the actual probability a single ordinary activation block is exactly **one lower** than its wrong even attractor. Choose the number M of marked first pairs with 2Mp approaching

    ν_H = −log(1−r_H),         r_H=3/4−1/(8H),

with error o(n^−1/2), and use a complete active subtree containing 2M selected independent block positions and only O(1/p) activation blocks in total. This is feasible by multiplicative calibration of p to o(1/√n), whose offline implementation was given in 7784b0df…; the integer M error is at most O(p) in Poisson intensity and √n p→0 by (1). Leave off-path siblings ordinary as in that construction. Then the empirical singular-value law of E/(Δ√n) is quarter-circle of component variance 3/16, and

    ||E||₂/(Δ√n) → √3/2

in probability. This is an actual deterministic arithmetic schedule with sparse exact midpoint changes, not simulated independent noise. The statement is scoped to the positive uniform operands and its dimensional window; switching only a few midpoints at arbitrary precision or in arbitrary GEMM is not claimed. Entrywise error variance at the tuned schedule is 3/16, so it does not minimize per-entry MSE (early all-odd would have lower per-entry squared error but coherent sign).

## 1. Whole-matrix rather than finite-list Poisson comparison

Index one indicator for every selected activation block and every output edge (i,k). Its value denotes that the block's ordinary tree hit the correct lower neighbor. Different blocks use disjoint operand lanes and are independent. Inside one block an edge indicator is independent of the **joint family** of indicators sharing neither endpoint, since they use neither its row nor its column array. Thus the usual line-graph dependency neighborhoods of size O(n) apply without a conditional dependence term. Each marginal is p, and distinct same-block neighboring outputs satisfy by (3) of 7784b0df…

    p_2 ≤ C p exp(−c φ^j).

Apply the process version of [Arratia–Goldstein–Gordon, Theorem 2](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf) to all (block,edge) indicators. If there are 2M=O(1/p) selected blocks, the process error in total variation is

    O(b_1+b_2)=O(n³ p + n³ exp(−c φ^j))=o(1).

The b_3 mixing term is zero by the exact dependency neighborhoods. Sum the indicators along each edge over selected blocks and then record their positivity. Under the independent reference Poisson process the results are jointly independent Bernoulli with parameter r=1−exp(−2Mp). Aggregation cannot increase TV. This argument controls the entire n×n indicator array, not only fixed subarrays.

There are O(1/p) activation blocks total in the one active subtree. The union probability of any undesirable third word is O(n² q/p)=o(1) from dfd4ff7d… and (1). The chance of an unselected first pair containing both correct words is O(n² p)=o(1) by independence of its two lane blocks. The sum of ordinary off-path sibling excursion probabilities for all n² outputs is o(1) by the large-depth golden upper bound (even the first such sibling has area measured in O(1/p) activation blocks; its exponent is much larger than φ^j). Thus on an event of probability→1 the physical final translated word for every edge is exactly its active-mask indicator with sign negative in the original wrong-even-word chart. Coupling to the independent Bernoulli matrix via total variation is valid **even though the true exact matrix product still depends on those indicators**.

## 2. Transfer the microscopic matrix norm

Let B be the actual correct-word indicator matrix on the good event, and G the exact stored-dot count relative to N_H=9H/8. Then E/Δ=−B−G. Its exact expectation reference at each entry is E G=−r_H, and Var G=σ_H² λ²/4, regardless of shared operands. Consequently

    E ||(G+r_H J)/√n||_F² = n σ_H² λ²/4 → 0.

The calibrated discrepancy |r−r_H|√n→0 perturbs the normalized operator by o(1), since ||J||₂=n. The independent centered Bernoulli reference of variance r(1−r)→3/16 has quarter-circle law and spectral norm→2√(3/16) after √n scaling by the classical iid sample-covariance edge, e.g. [Yin–Bai–Krishnaiah](https://link.springer.com/article/10.1007/BF00353874). If using that theorem just for a fixed entry distribution, couple the Bernoulli parameters to the limiting 3/4 by common uniform variables: the centered difference entries are independent bounded with variance O(|r−3/4|), hence have normalized operator norm→0 by the standard bounded iid/dimension-free row-column variance estimate of [Bandeira–van Handel](https://arxiv.org/abs/1408.6185). This does not require n/H→0 or dropping r_H before centering. The total-variation transfer plus the Frobenius estimate above finishes.

The original ordinary tree and the early all-correct variant instead have coherent scales .75 n and .25 n in these same upper ulps. The patch trades individual correct rounding for distributional debiasing at very few eligible nodes. A use requiring all output entries individually correctly rounded should not use this tuned stochastic-looking *deterministic* masking scheme.

## Scalar precision optimality among asymptotically unbiased treatments

This schedule attains the **smallest possible limiting one-entry MSE** among asymptotically unbiased estimators whose final output is one precision-p word, on this particular family and upper-ulp normalization. This does not claim optimal spectral constants among arbitrarily dependent estimators. To prove the scalar lower bound, let K be any reported normalized word relative to N_H and G the exact normalized dot. There is no representable word strictly between −1 and 0 in this local binade, so K(K+1)≥0 even if a candidate output is in another binade. In the subcritical regime G→−3/4 in L². If E(K−G)→0 then E K→−3/4. Subsequence by subsequence where the candidate MSE is bounded, Cauchy shows E(K−G)²−E(K+3/4)²→0. But

    E(K+3/4)² ≥ (1/2) E K + 9/16 → 3/16.

If the MSE is unbounded the limiting lower bound is automatic. The tuned two-word law attains equality; the ± exact-dot bias of the individually correctly rounded one-word alternative is precisely why it has a smaller *biased* MSE yet a coherent n term on this ensemble. No universal precision lower bound independent of the exact macro phase is inferred.

One may similarly set an entry-specific deterministic selected-pair count M_(i,k) within a common active subtree to prescribe independent Bernoulli reference biases r_(i,k) (bounded away from one, and zero allowed) in the same whole-array TV window. The dependency neighborhoods only shrink, the total block budget remains O(1/p), and the previous Poisson bounds hold uniformly. This permits testing structured bias models under the *same* rounded-product and addition tree with only a sparse tie-mode mask difference. The constant choice r_H above is the one that removes the coherent bias here.
