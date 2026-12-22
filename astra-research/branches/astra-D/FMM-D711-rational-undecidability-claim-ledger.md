# D711 · Private claim ledger for the rational reconfiguration result

## Main audited claim (D705)

There exists a fixed ordinary square matrix multiplication shape, fixed number of products, and fixed maximum number of products per move, for which there is **no algorithm** that always decides whether an input rational formula can reach its first shortening through exact refactors at the same product count. The first shortening can be required to be an ordinary shared-factor merge. A separate fixed-target connectivity question on the same template is also undecidable. These are c.e.-complete, not a practical statement about current solver speed. The numerical constants are constructive through a fixed register program but are not claimed small. This proof does not alter any known rank bound.

### In plain terms

Take a correct matrix multiplication algorithm and allow a local move to replace a few of its products by the same number of other products, provided the exact output stays unchanged. Even with the matrix size and move budget fixed once and for all, there is no universal way to tell whether such moves can eventually reach a point where one product can be deleted. In the proof, the local state records the steps of a fixed register machine, and a single deletion becomes reachable exactly when that machine halts. Choices of rational intermediate coefficients do not add a shortcut: two encoded states exposed by one short move must agree on one protected configuration block.

The construction needs **unbounded rational precision** (D712 keeps absolute magnitudes at most one) and allows **arbitrary bounded packets**, not just the usual elementary two-product flips. It is not a proof that a shorter formula does not exist globally. In the near-prepared-recursive variant (D707), a shorter background formula is known from the start; the undecidable question is entirely about the allowed local route to a first saving.

### Evidence and dependencies

- D705 proof SHA 028fd5dc…, main geometry §§1–6. Corrections before this version: canonical terminal witnesses are explicitly reset by free/refreeze without changing terminal data. No change to source/probe logic or mode arity.
- D's exact Fraction audit SHA 2ec82a04…: 496 exact intermediate tensor checks; gating copies per mode 1→33 increase raw affected term count 26→154; the exposed update stays 22 slots, free-edit 16.
- C's independent §3/4 audit SHA 5aa5d888…: independent tail/bridge compiler, 61 equations and 1,720 products, exposed packet size fixed at 12 in its different fixture, free-edit 16. Prep-zero and separating modes from high-degree equations were necessary.
- F219 independently checked the functional source and signed C885 terminal trigger: counter congruence classes mod Z are invariant along steps, backward walks cannot change whether a functional trajectory ends at a terminal, and the sole-positive-clause exposure cancels all tie and probe rows. Its module replay was performed in branch F.
- Established dependencies: register-machine simulation, minimum identity-anchor readback from the pinned user repository, C881 literal packet separation, and C885 exact marginal probe. None of these alone gives rational unbounded-horizon undecidability. The new bridge is fixed-shape arithmetic reconfiguration with protected configuration blocks and an effective bounded positive refactor independent of the number of copies.

## Separate corollaries and nonclaims

- D706: integral starting factors, separately an integer-only path construction using four squares, and undecidable fixed slices for growing arity up to N²/subpolynomial loss. Four-square variant not asserted over C; inverse variant sound with arbitrary R/C intermediates on rational starts.
- D707: for a suitably prepared k-wise independent recursive background, rational undecidability already at r^h+O(1) products on side s^h. This is additive above the exhibited prepared background, not the unknown optimal rank.
- D708: one fixed endpoint graph is universal for c.e. equivalence relations, via a separate source hub graph. This is stronger than c.e.-completeness of the pair language; plain user-facing explanation need not lead with it.
- D709: no computable upper bound for shortest successful paths, peak rational atom height, or the intrinsic anchor-normalization ratio in real/complex lifts. The norm statement is not a floating-point reliability claim.
- D710: explicit noncircular way to choose the fixed arity and extension to saving at least h for any fixed h by h distinct terminal triggers. No promise of exact global possible savings.
- D704: goes in the opposite direction for **intrinsic Boolean identity-anchor encodings over fields with more than three elements**; exact 2→2/3→3 minimum refactors preserve a Boolean master in such a chart. Do not extrapolate D705 down to elementary-only moves.

Search prior art on immediate rational shortening only if discussing it: C888 already ties that different one-step question to rational polynomial feasibility. D705 is an unbounded-horizon dynamics reduction, so it neither resolves nor assumes decidability of rational polynomial feasibility. Initial literature checks saw the original flip graph and separate matrix-semigroup undecidability; do not make a blanket “first ever” priority claim without broader external research.

All notes and replays local; no publication.
