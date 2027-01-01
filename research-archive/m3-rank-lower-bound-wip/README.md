# The 3 × 3 matrix multiplication rank lower-bound project — work in progress

**Research snapshot updated 1 January 2027. Not a completed Lean theorem or a certified new rank record.**

The target is ordinary tensor rank at least 22 over every field K. In exact bilinear notation, if AB = Σ a_i(A)b_i(B)W_i for all 3 × 3 matrices A,B, where a_i,b_i are arbitrary K-linear forms and I is a finite index set, the proposed conclusion is |I| ≥ 22. This is not yet a certified result of this archive. No rank equality, border-rank bound, or matrix-multiplication exponent improvement is claimed.

The internal mathematical candidate has been assembled and independently cross-checked across its known local cases. It is not externally peer-reviewed, and the complete formalization and source assembly are still in progress.

## What is new

- [Checked source inventory and exact scopes](VERIFICATION.md): 2082 additional kernel-checked source files in separately dated incremental snapshots, including global-integration foundations, native conductor and graph/certificate components, the entire local low223 physical dispatcher, additional low222 terminals, the odd matching proof prefix, fixed regular I4 and the two I5 f(theta)=0 local branches.
- [Corrected mathematical dispatch](analytic-drafts/Candidate-proof-map.md): the current all-field scope, noncircular capacity chain, remaining formal gates, and all 28 physical graph cases.
- [Odd matching canonical-link reduction](analytic-drafts/Odd-matching-canonical-link.md): the homogeneous product-bank argument and exact matched-class guard (analytic, not yet the complete checked terminal).
- [Fixed I5 rank-one normal argument](analytic-drafts/Fixed-I5-rank-one-normal.md): the case-specific physical compatibility repairs (analytic, not yet the complete checked terminal).
- The earlier [moving invertible Hinv terminal](analytic-drafts/Hinv-polynomial-terminal.md), [odd matching plane guards](analytic-drafts/Odd-matching-plane-guards.md), and [corrected fullpoint-four dependency](analytic-drafts/Ordinary-span-four.md).

The original source snapshots and prior credits are retained. The dated additions are exact copies of previously checked local source modules, **not an aggregate standalone Lake project**. They have separate source checksums and import inventories. Object binaries and private logs are not distributed. Some dependencies remain outside the archive, and overlapping module names must be reconstructed coherently; no fresh unified build of this archive has been run.

## Prior theorem and provenance

The known all-field lower bound of 21 is due to **Andrey Ivanov**, [AIV5/mmrank21, commit cb1557b7ea80ea66fae4714628663d8c1df7a48d](https://github.com/AIV5/mmrank21/tree/cb1557b7ea80ea66fae4714628663d8c1df7a48d). The archived compatibility port retains the original Apache-2.0 [LICENSE](lean/foundation/third-party/Ivanov/LICENSE), [NOTICE](lean/foundation/third-party/Ivanov/NOTICE), and [compatibility patch](lean/foundation/third-party/Ivanov/lean-4.38-compatibility.patch). It is credited prior work and is not claimed as a discovery. The upstream challenge placeholder is not included.

Pinned verification: Lean 4.38.0-rc2, compiler commit f0762daa887268d43a6198ba4c4eed7f8e3ad59b, Mathlib commit bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04. See [foundation replay instructions](lean/foundation/REPLAY.md).

## Completion gates

Complete the remaining atom-forcing geometry and physical residual terminals, reconstruct the full dependency closure, perform a fresh coherent build, and audit the unconditional public arbitrary-field theorem with only standard axioms and zero sorry. Mathematical proof drafts, incremental checked modules and the conditional global interface are not substituted for this final result.
