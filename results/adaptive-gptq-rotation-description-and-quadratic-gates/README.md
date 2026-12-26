# Adaptive GPTQ rotation: complete information frontier and a sharp quadratic gate obstruction

26 December 2026. A high-rate worst-input theorem about selecting the rotation of a layer covariance or positive definite Hessian. It does not concern finite-rate LLM benchmarks or new matrix multiplication exponents.

An optimal dense data-dependent rotation can attain the geometric mean Cholesky pivot, as the recent [Keung et al. result](https://arxiv.org/abs/2610.18139) and classical geometric mean decomposition already establish. The remaining question here is whether learning a *fast* rotation can always recover that optimum, without the per-column step allocation of waterfilling. We prove an information and representation barrier even when the learner sees the entire Hessian and computes without restriction.

## Results

For every sufficiently large n, any condition cap kappa>=2, and any small positive target high-rate basis gap eps:

* **Complete rotation-description complexity:** the minimum worst-case number of bits for selecting a rotation from a public input-independent catalogue is Theta(n² log kappa + n log(1/eps)). The lower admits arbitrary adaptive rotation choices, independent public randomness and full access to the Hessian. The upper is an existential deterministic universal catalogue; efficient search or catalogue storage is not claimed.
* **Continuous elementary-gate lower:** arbitrary data-dependent coordinate Householder or Givens gates with unrestricted exact real parameters and adaptive locations require total support at least Omega(n² log kappa/(log n+log kappa)) to reach a fixed small gap on every Hessian. For kappa>=n^c with fixed c>0 this is Theta_c(n²), matching the dense exact geometric mean rotation's representation. This is a gate/apply representation statement within the specified orthogonal-gate model, not an arbitrary algorithmic-time or hardware lower bound.
* **Finite dyadic adversaries:** the lower bounds already hold for bounded ordinary fixed-grid symmetric Hessians of O(log n+log kappa+log(1/eps)) binary digits per entry, with the same condition cap. No compact exponent or exact matrix multiplication primitive is needed.
* **Shared-rotation obstruction:** for a constant-size family of independent adversarial Hessian eigenbases with the same two-point spectrum at sufficiently large condition, even an arbitrary dense common rotation fails to attain the small average gap with high probability. Individual dense geometric mean rotations remain possible.

The [fixed-condition proof](fixed-condition/PROOF.md) develops the collective Cholesky pivot-gradient concentration, a sequential Beta small-interval lower and uniform Rayleigh-geometric-mean small-ball upper. The [wide-condition proof](wide-condition/PROOF.md) sharpens both sides uniformly in kappa, via the retained high-eigenspace Beta tail, and gives the exact quadratic gate regime and ordinary fixed-grid transfer.

Prior GMD and optimal input-dependent rotation results, the primary November 2026 random-GPTQ theory, learned rotation work and the classical Frerix-Bruna covering obstruction for approximating a prescribed Haar orthogonal basis are credited in the proofs. This theorem concerns any orthogonal basis attaining the scalar high-rate objective, not approximating any specified eigenbasis.

## Reproduction

Run

    bash replay_all.sh

The two standard-library exact Fraction checkers test literal pivot minimizers and collective differentials, Schur inverse identities and retained multiplicities, rational two-coordinate tilted Rayleigh cancellation including conditions up to 2^128, beta tail integrals, pivot determinant recurrence and orthogonal gate telescoping. These are deterministic algebraic controls; the analytic probability and asymptotic statements are proved in the two notes.

The earlier random-rotation [fake-Haar and permutation-free three-stage profile](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/da7db916cd0800ee63ede7dad534feca8b430b8b/results/gptq-correlated-and-permutation-free-complete-three-stage-profile) is unchanged. No claim is made about weight-side rotation entropy, finite-level performance, actual LLM error, wall time, energy or ordinary MM exponent.
