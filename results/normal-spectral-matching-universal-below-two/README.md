# A universal normal spectral-matching bound below two

December 26, 2026.

**Theorem.** For arbitrary complex normal n-by-n matrices A and B, with eigenvalues counted with multiplicity, let

```math
d_\infty(A,B)=\min_{\pi\in S_n}\max_j |a_j-b_{\pi(j)}|,
\qquad
w(E)=\max_{\|x\|_2=1}|x^*Ex|.
```

Then

```math
\boxed{d_\infty(A,B)\le \frac{200}{103}\,w(A-B)
\le \frac{200}{103}\|A-B\|_2.}
```

The first bound is strict when the matching distance is positive. In particular the dimension-independent spectral-norm constant is at most 1.9417475728..., less than two. This reduces the previously reported classical universal upper bound 2.9038872828 by approximately 33.1%, and gives the stronger perturbation measure of the numerical radius.

**Sharp constant not determined.** The exact value of $C_{\rm normal}$ is the longstanding problem [SP-07](https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/main/eigenvalues-and-inverse-problems/SP-07/README.md), whose November 28, 2026 status is partial. [Tang, arXiv:2609.09177v2, October 2, 2026](https://arxiv.org/html/2609.09177v2), states the historical dimension-free comparator in the introduction and supplies distinct, sharper finite-dimensional singular-value bounds. The November SP-07 continuation further improves those bounds in some dimensions. The present theorem is an upper bound valid in **every** dimension; it does not determine the sharp constant, improve any particular lower bound, or supersede smaller valid finite-dimensional upper bounds.

## Proofs and exact certificates

* [Positive disk localization](positive-disk-localization/README.md): a direct analytic proof of the separate constant 2.21. A failed strict-distance matching yields intersecting spectral subspaces by Hall's theorem. Their common vector defines disjoint compact disk-supported vector functions; Plancherel and the real Hilbert unit-sphere angle inequality give the bound. The sign of a one-variable integral is certified using exact rational polynomials.
* [Signed radial kernel and angular-control proof](signed-angular-control/README.md): the stronger constant 200/103. The entire radially averaged relative unitary evolution has an angle that is Lipschitz with constant w(A-B). A signed compactly supported radial Fourier test has exact zero integral on the Hall witness. The angular speed constraint forces its integral to be strictly positive if $w(A-B)/d_\infty(A,B)\le 103/200$. The certificate uses 25,600 exact signed-integral cells and 1,222 possible angle states, exact integer dynamic programming, and rational Taylor and infinite-tail bounds. No finite-dimensional matrix simulation, estimated numerical sign or black-box solver is used in the proof.

**Prior and boundary.** The spectral-subspace mechanism and dimension-independent Fourier bound trace back to Bhatia–Davis–McIntosh (1983) and [Bhatia–Davis–Koosis (1989)](https://doi.org/10.1016/0022-1236(89)90095-5). [Bhatia–Holbrook (1987)](https://doi.org/10.1016/0024-3795(87)90026-7) already treats numerical-radius arclength bounds along paths of normal matrices. The new proof does not assume a short normal path, nor improve the auxiliary inverse Sylvester/Fourier $L^1$ extrapolation constant. [Bondarenko et al., 2504.05205v2](https://arxiv.org/abs/2504.05205v2) concerns that auxiliary Fourier extremal function, and [Parusiński–Rainer 2603.23056](https://arxiv.org/abs/2603.23056) retains a universal bound below 3. Fresh December 26, 2026 direct arXiv/GitHub and recent primary-paper search found no equal-scope bound below two; this bounded prior search is not a proof of universal priority. No arithmetic exponent, hardware claim or solution of the exact sharp-constant problem.

## Reproduction

Run `bash replay_all.sh` (Python 3 standard library). Both exact proof-verification streams have preserved source scripts and expected JSON outputs. The signed proof certifies a positive lower bound greater than 1/1000; its rational bound rounded downward to a $10^{-9}$ grid for display is 0.006981302. The analytic implication follows from the mathematical proofs, not from numerical experiments.
