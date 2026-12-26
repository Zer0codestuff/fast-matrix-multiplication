# Complete local GPTQ pivot law for shared fake Haar and the sharp three-round sign-only frontier

26 December 2026. Two exact-real mathematical results about high-rate GPTQ and free compression, with finite exact rational reproductions.

The primary November 2026 paper [How Much Does Random Rotation Help GPTQ? Sharp Worst-Case Rate Gaps in the High-Rate Regime](https://arxiv.org/html/2611.01669v1), Appendix A.5, establishes a lower bound for liberating rotations and explicitly leaves the matching upper open for fake Haar. The difficulty is a local matrix element: a single diagonal of a compressed inverse, not its normalized trace.

The two proofs here resolve that missing upper for the actual shared-permutation rotation and settle the worst-input number of permutation-free Sylvester sign rounds for universal local convergence.

## Results

* [Correlated fake Haar and quantitative isotropic free compression](correlated/PROOF.md). If a unitary rotation is invariant in law under simultaneous signed-permutation conjugation and all entries have magnitude at most polylog(n)/sqrt(n), every preselected polynomial-size family of deterministic compression/test-vector matrix elements obeys the free inverse-compression law. This includes U=W^* H W with ONE shared signed permutation W, and the independent signed-permutation variant. The proof uses a low-Frobenius-norm centered rank-one factor in Anderson-Farrell's multilinear partition estimate, including products of disconnected trace cycles, with a tracked degree-dependent constant.
* [Three sign-only Hadamard rounds: sharp for fixed-order Sylvester](three-rounds/PROOF.md). Three stages D_1 H_1 D_2 H_2 D_3 H_3 suffice for the same individual-pivot and free-compression law over deterministic coordinate projections, with NO input permutation and NO independent output order. For general deterministic projections a trailing independent sign suffices. One and two rounds already fail on fixed-condition aligned Sylvester inputs; three is therefore the exact worst-input threshold in this particular natural-order architecture. The proof uses two-stage flattening of centered powers followed by an exact sign-parity moment bound for zero-diagonal intermediate factors.

Both bounds apply uniformly over a polynomial-size preselected family of probes, including operator-norm restriction to deterministic test subspaces of dimension n^(1/2-c) for any fixed c>0 within the stated range. For each fixed theta in (0,2), the resulting relative individual-pivot error tends to zero at condition number up to (log n)^(2-theta), with any prescribed polynomial failure exponent and almost surely. No convergence assumption on the input empirical spectrum is needed. The fixed-condition Haar high-rate basis gap and its known sharp worst-case functional consequently transfer to these laws. Each theorem specifies its own invariant/projection and real/complex scope.

These results concern exact matrix algebra and the high-rate entropy-coded GPTQ basis gap. They do not measure finite-rate quantization, LLM accuracy, wall time, energy, or ordinary matrix multiplication exponent. For Walsh the rotation itself is O(n log n) per vector; this is not a full GPTQ runtime claim. The previous [independently ordered local-pivot result and fixed-order two-round full-rate obstruction](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/4d4b6ece952d781899e282d3dbb868902681be61/results/gptq-fast-rotation-local-pivot-and-polarized-rate-frontier) is preserved.

## Reproduction

Run

    bash replay_all.sh

The standard-library Fraction checkers test literal shared signed-permutation coefficients, exact sums over equality patterns, dependent trace/root products with common randomness, diagonal-power identities, deterministic projection reductions, exact Chebyshev polynomials, and inverse/Cholesky identities. They are finite algebraic controls; the analytic concentration and comparison arguments are in the proofs. No training data, model weights, hardware logs or numerical seeds beyond the public deterministic test seeds are required.

The primary GPTQ result, Anderson-Farrell arXiv:1302.5688v4 and related trace/moment/fast transform literature are credited in the proofs. No claim is made to solve Anderson-Farrell's more general deterministic-replacement question.
