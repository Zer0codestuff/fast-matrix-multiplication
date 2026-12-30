# Exact integer characteristic polynomial and invariant factors at matrix multiplication bit complexity

This mathematical manuscript gives a bounded-error, uniform randomized algorithm for the characteristic polynomial and every Frobenius invariant factor of any integer matrix with B-bit entries, using soft-O(n^a(B+1)) bit operations for a feasible bit-effective all-ring matrix multiplication exponent a > 2.

The proof combines nested projected sequences at their current exact integer coefficient height with a local lifting method for small invariant factors, including repeated roots. It addresses the integer-bit question stated by Pernet in 2023, while building on Villard's distinct November 2026 ring-operation compression paradigm. The main result does not assert a new multiplication exponent, a Las Vegas certificate, a hardware implementation, or a speed measurement.

- [Mathematical proof and primary literature](PAPER.md)
- [Exact small-fixture replay](verify.py)
- [Expected replay summary](replay.json)

Replay with standard Python 3 (no external dependencies):

```sh
bash replay.sh
```

This checks `SHA256SUMS` and compares `python3 -IB verify.py` byte-for-byte against `replay.json`.

The exact fixture replay tests the algebraic identities and does not implement the asymptotically fast matrix kernels. It is not a benchmark.
