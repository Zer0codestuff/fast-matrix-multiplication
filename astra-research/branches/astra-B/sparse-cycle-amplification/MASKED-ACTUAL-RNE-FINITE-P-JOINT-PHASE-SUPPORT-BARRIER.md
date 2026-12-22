# Joint phase Haar cannot certify a uniform logarithmic-p lower on the sparse masks

Local simple scope check, not an algorithm or lower on the true arithmetic problem. It shows why the positive O(log Q)-bit onset cannot be compared to the global Haar/RNE lower at that same precision merely by asking for quantitative convergence of all phases.

Let N be the number of physical input coordinates and d the number of independent nominal product basis directions. Stored inputs are p-bit RN of iid uniform [−1,1]. For any fixed δ∈(0,1/2), choose K≈log₂(N/δ). With probability ≥1−δ every real coordinate has magnitude ≥2^−K (by a union bound); allow one more binade after storage. On that event each stored coordinate has no more than 2^(p+1)(K+2) possible values: p-bit mantissa, two signs, and K+2 relevant exponents. For any deterministic circuit, even the **one-bit signs** of all d scaled hypothetical independent ULP corrections are a deterministic function of those stored inputs, with at most
```
                  2^{ N[p+1+log₂(K+2)] }
```
possible outputs on this event. Under a d-fold Haar cube of residuals the same signs are independent unbiased bits. Thus total variation of actual sign law versus this Haar-sign law is at least
```
          1−δ−2^{N[p+1+log₂(K+2)]−d}.
```
Choosing the actual set of high-probability stored-possible signs as the test proves the bound. There is no claim of total variation convergence in the underlying continuous residuals (which would fail trivially for a discrete law); using one sign bit per coordinate makes the barrier substantive.

For the literal affine incidence masks E=Q³, N=2Q²w and d≥E, so the global independent phase-probe method cannot approximate even sign law at p=O(log Q) and thin polynomial width w=Q^α, α<1. The information requirement for nontrivial approximation is p≥Ω(Q/w) up to log-log corrections. This does not contradict fixed-size p→∞ Haar, or the exact-linear-stage finite-p lower, which uses only pairwise phases and variance rather than the full residual vector. It does not show real finite-p isolated-product circuits are stable at low count; it shows that a genuinely different argument is needed to lower-bound them at those precisions in the fully rounded setting.
