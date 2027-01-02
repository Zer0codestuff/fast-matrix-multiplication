# Independent cold verification of the full Brézis formalization

The exact published mathematical result is the unrestricted boundary blow-up radiality and strict outward-derivative theorem in every dimension **n ≥ 2**. The elementary one-dimensional case is not asserted by this Lean file. The formal theorem is `Brezis.brezis_boundary_blowup_all_dimensions : Brezis.Statement` in `src/ActualGoodAnnulus.lean`; its literal definition is in `src/Statement.lean`, and the final compiler audit is in `STATEMENT-AXIOMS.txt`. No additional regularity or eventual monotonicity assumption is present.

## Exact source and toolchain

Frozen source SHA256SUMS: `073d291580c2afb6666ee28dd4222884510490bb0b048fc1459aa6932251ca71`. All 180 listed source files checked before and after each rebuild; 177 Lean modules (176 proof/prelude and one statement audit), totaling 19,721 lines. No local `.olean` files were supplied or reused. Lean 4.38.0-rc2 official commit `f0762daa887268d43a6198ba4c4eed7f8e3ad59b`; official Mathlib revision `bbbb05b640e11d0a3f7fbfa17418dee8d11a8e04`, unchanged tracked sources.

## Cold replay results (2027-01-02 UTC)

- Coordinator: fresh absent build directory, exit 0, 177/177 actual modules, 406.947 seconds, literal full theorem and standard axioms. Complete replay output in `COLD-REPLAY.txt`, SHA-256 `60a1d133d15dc3a1d745d238cba38aeb00408fba070a5fc2a0e53b8f261a81a1`.
- Independent hostile reviewer and cold rebuild: separately chosen fresh absent build directory, exit 0, 177/177 actual modules, 406.542 seconds, literal statement/axiom audit PASS. Both final `ExactStatementAudit.log` files were byte-identical, SHA-256 `81c967ecc39deba73e382cfb51e9c897ca9451dc1b38eb2ae12b8f7e54536c25`.
- The 177 actual regenerated `.olean` files from the independently cold-built directories were **all byte-identical**. Their SHA-256 hashes are included in `COLD-OLEAN-SHA256SUMS.txt` (compiled binaries themselves are not shipped). The final `ActualGoodAnnulus.olean` SHA-256 is `56bcc507d89bfef970fc3fed94fe8be7c0fdb1b8f56362b50731e9b98a10308c`.
- The complete main proof's exact kernel dependency report is `[propext, Classical.choice, Quot.sound]`, only ordinary Lean foundational axioms. No `sorryAx`, placeholder, or unverified external theorem has been used. The cold build also checks all source files for prohibited placeholder/unsafe declarations before compilation.

The independent proof audit checked the actual original hypothesis/conclusion definitions and theorem linkage, and confirmed the classical Keller--Osserman primitive-tail condition. Costin--Dupaigne (2010), [arXiv:1003.3578](https://arxiv.org/abs/1003.3578), Conjecture 1.6, is the primary comparator; the theorem covers its full nontrivial dimension range, without its paper's extra semimonotonic special case. This is a pure mathematical result, not a measured hardware result.

To reproduce, follow the frozen `README.md` and `replay.sh` with the pinned official tools and an absent destination. Fresh build times are descriptive, not claimed as reproducibility targets.
