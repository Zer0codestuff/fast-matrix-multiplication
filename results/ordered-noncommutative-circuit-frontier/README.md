# Exact ordered noncommutative circuit exponents

**Conditional on the explicitly named late-2026 unrefereed primary theorems.** This project establishes new exact circuit consequences of the integral two-cut decomposition, sharp trilinear-format asymptotic rank, and (for the matching lower) Euclidean tensor prices. It does not independently establish those external theorems.

For a fixed field and fixed degree, with alphabet size N tending to infinity:

| Scope | New exponent |
|---|---:|
| Weighted ordered crossing, alphabets N^a and N^b, exact and border circuits | exactly sqrt(a²+b²) |
| Worst symmetric degree at most four or five; four- and five-row ordered permanents | exactly sqrt(2) |
| Every symmetric degree at most six, including ABCABC | at most 51/25 |
| Every fixed symmetric degree d | at most 3d/(4 sqrt(5)) + O(1) |

The last additive constant is independent of d. The leading coefficient is approximately 0.33541. Upper exponents mean achievable with every fixed positive slack. Only the first two rows are claimed sharp. These are division-free ordered algebraic circuits, not rearrangements permitting noncommuting variables to commute.

The first two rows close the gap from the [November 27 kernel-checked 5/3 upper](https://lemmata.iol.berlin/crossing-decomposition); the strongest corresponding rank-only lower was already known, and is credited. The third addresses the explicitly identified degree-six problem, and the final row handles all chord arrangements, not just the repeated-word family. The fresh December 24 literature gate and scope comparisons are detailed in the proofs.

* [Sharp weighted crossing, low-degree theorems, and fixed-tensor reader compiler](SHARP.md).
* [Universal six-sector construction, simultaneous three-cut budget, and all-degree compiler](SIX-SECTOR.md).

Developed jointly within the project research team: the weighted ordered-reader and low-degree arguments, and the six-sector multicut construction and synchronized word compiler. Independent adversarial mathematical checks and cold exact finite replays were performed.

Reproduce the finite structural checks with `bash replay.sh` (Python 3 standard library). They check actual integral coefficient expansions, ordered reader contractions, cyclic quotient reconstruction, matching and reserve ledgers, and rational format inequalities. They do not prove the imported asymptotic theorems or benchmark hardware.

No ordinary square matrix multiplication exponent improvement, bit-complexity theorem, or practical speed measurement is asserted.
