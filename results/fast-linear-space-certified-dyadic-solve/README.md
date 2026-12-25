# Fast certified sparse linear solves in linear bit workspace

**25 December 2026 — research theorem, not a hardware benchmark.**

For a nonsingular read-only integer or compact dyadic matrix A of order n, with m explicitly enumerable nonzeros, and a read-only right-hand side b, we give a Las Vegas finite-bit solver that emits a dyadic vector x with

`||Ax−b||₂ ≤ ε ||b||₂`.

Writing τ = B + log(n+1) + log(κ₂(A)+1) + log(1/ε), where B bounds encoded input widths, the expected bit work is **Õ(m n τ)** and total writable storage is **O(n τ) bits**, including temporary data and exact certificates. The algorithm is not given the condition number. The input is immutable and the output is write-once. A dense input without sparse enumeration is charged as dense.

For sparse m = Õ(n), polynomially bounded integer inputs, polynomial condition and inverse-polynomial tolerance, the joint guarantee becomes **Õ(n²) expected bit work and O(n log n) writable bits**. This addresses the normwise residual variant of the linear-space time question identified in Liu–Nguyen–Yang, SODA 2026 ([paper, pp. 2 and 33](https://arxiv.org/pdf/2507.02433)). It is not a solution of their unrestricted conditioning-free, componentwise relative approximation problem, nor their separate O(n)-bit question. Kelner's [September 2026 paper](https://arxiv.org/html/2609.38101v1) already gives the same soft bit-time dependence deterministically, with quadratic workspace. The improvement here is simultaneous time and strict linear writable space, with zero-error randomized certification.

The key is to recover a common denominator of the shifted system I+RA using scalar projections of a stream of lifted digits, then certify it via bounded signed carries and reconstruct only the needed output prefixes. The underlying shift is due to Kelner; the use of integerization/carries to lift in small space is due to Liu–Nguyen–Yang; random denominator probes are established in exact rational solving, including FLINT. These are credited in the proof, not claimed as new. The new result combines them into a certified denominator-first stream requiring no stored long vector of residues. An exact common-denominator, digit-major output is also available for I+RA in linear workspace, even if A is singular.

- [Main theorem and proof](PROOF.md)
- [Strict O(n τ)-bit workspace proof](STRICT-BITS.md)
- Two exact Python 3 checks with frozen JSON outputs. Run `bash replay.sh` to validate all manifest hashes and reproduce both outputs byte for byte.

Review scope: independent mathematical hostile review covered projection and reconstruction, exact signed certificate, prefix and magnitude conversion, general compact input normalization and residual bound; the strict-workspace supplement was separately examined. The fixtures are exact finite checks of proof identities, not a runtime benchmark or a formal verification of the full asymptotic theorem. There is no new ordinary matrix-multiplication exponent, IEEE/accelerator performance claim, or unconditional componentwise guarantee for the original unshifted system.
