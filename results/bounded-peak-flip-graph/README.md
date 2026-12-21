# Flip reachability remains PSPACE-complete with a peak allowance

Start with two correct ordinary square matrix multiplication algorithms of the same product count. A path may use flips, merges and plus moves, and may temporarily pay up to s additional products. Deciding whether the path exists is PSPACE-complete for every fixed s≥0 over every fixed finite field. The reduction also works for arbitrary exact replacements with at most w terms per side, for any fixed w≥2. The complexity bound is uniform for unary s and w. Over F₂ the result still holds after identifying algorithms by physical matrix multiplication symmetries.

Unbounded weak connectivity does not settle this problem. The cap can only be exceeded by leaving the input graph. The proof reads a legal constraint-logic configuration from a rank-defective matrix completion, even when a rewrite changes which terms carry the completion. A varying first-factor retraction transfers that argument to correct ordinary square algorithms with no restrictions on their intermediate factors.

- [Bounded-peak proof and prior work](BOUNDED-PEAK.md)
- [Physical symmetry quotient over F₂](ERASURE-GUARDS.md)

## Exact checks

Run with Python 3 and the standard library:

```sh
set -o pipefail
shasum -a 256 -c SHA256SUMS
python3 -B verify_robust_core.py | cmp - core-replay.jsonl
python3 -B verify_guard_code.py | cmp - guard-replay.jsonl
```

The first replay checks all coefficients of its four replica-core fixtures on F₂, F₃ and F₅ by exact sparse equality. It covers 411,453,729 coefficient positions across the fixture formats, 3,324 stepwise literal two-term identities, two replication sizes, and nonzero-rank negative controls. The second checks 1,267 guard erasure cases, replays two full ordinary 4-square coefficient tensors in its retraction test and exercises a change of first-factor pivot with one extra term. The finite checks illustrate the proof; they do not enumerate the asymptotic reachability instances.

The ordinary embedding, the changing-retraction estimate, the replica readout and the binary symmetry argument were checked independently. Both replays were independently rerun byte for byte. No matrix multiplication scalar-product record, exponent improvement, or hardness of deciding unrestricted tensor rank is claimed here.
