# Topological Obstructions and Rank-Two Traceless Sampling for Generalized Phase Retrieval (FR-11)

Sharp restricted optimality theorems, exact all-degree topological obstructions, and explicit rank-two traceless sampling families for **OpenProblemsInNLA FR-11** (minimum number of quadratic measurements for real and complex generalized phase retrieval).

## Headline Results (`PROOF.md`)

Write `m_F^{(2, 0)}(d)` for the minimum number of quadratic measurements when every measurement matrix has rank exactly two and trace zero.

1. **Theorem 1 (All-Even Complex Rank-Two Traceless Sampling and Exact `2^j + 2` Thresholds):** For every even `d >= 4`, constructs `4d - 6` linearly independent complex Hermitian measurements of rank two and trace zero with Gaussian-integer entries (two-polynomial sampling plus shifted two-point imaginary correlation), proving `m_C(d) = m_C^{(2, 0)}(d) = 4d - 6` for every `d = 2^j + 2` (`j >= 1`, including `m_C(4) = 10` and `m_C(2) = m_C^{(2, 0)}(2) = 3`), matched by a self-contained spin-c K-theory proof of `m_C(d) >= 4(d - 1) - 2 popcount(d - 1) + 2`.
2. **Theorem 2 (Real Even Rank-Two Traceless Sampling and `2^j + 1`, `2^j + 2` Exact Values):** Constructs `2d - 2` integral real symmetric rank-two traceless measurements for every even `d >= 2`, giving `m_R(d) = m_R^{(2, 0)}(d) = 2d - 2` for every `d = 2^j + 2` (matched by a self-contained twisted-Gysin cohomology calculation on `Gr_2(R^{2^j + 2})`) and `m_R(2^j + 1) = 2d - 1`, `m_C(2^j + 1) = 4d - 4`.
3. **Theorem 3 (Sharp 25-Measurement Completion Theorem in `C^8`):** Starting from the 21 polynomial Pauli readings in complex dimension 8, proves that **exactly four** additional Hermitian measurements (total 25, realizable as explicit traceless rank-4 Gaussian-integer matrices) are necessary and sufficient, ruling out 24 whenever the measurement span contains these 21 forms. Necessity splits on the signature-`(3, 3)` Pfaffian form `Q`: the positive case uses a topological degree obstruction on `CP^1 subset CP^5 -> S^2` plus Schur-complement positivity, and the negative case constructs a noncontractible `pi_1(SO(3))` loop over the boundary of the trace-one real PSD `2 x 2` disk.
4. **Theorem 4 (All-Degree Topological Obstruction for Projected Polynomial Squares and Height-4 `R^7` Witness):** Proves that for every `n >= 1`, every real hyperplane `H` in complex degree-`n` binary forms, and every real linear projection `R`, phase retrieval `f -> R(f^2)` requires at least `4n = 2d - 2` real measurements (`d = 2n + 1`), via an incidence-surface `S_{2n}` monodromy and hyperplane-intersection proof showing every real 3-plane in `P_{2n}` contains a product `F G` from `H`. In particular, **12** is exact within this entire construction class in `R^7`, accompanied by an explicit integral cubic family reducing maximum matrix entry height from 144 to **4**.

The unrestricted intervals `10 <= m_R(7) <= 12` and `24 <= m_C(8) <= 25` remain open.

## Verification and Replay

```sh
bash replay.sh
```

`replay.sh` checks `SHA256SUMS`, confirms `python3 -IBO verify.py` and `python3 -IBOO verify.py` both exit with code `2`, runs `python3 -IB verify.py` (pure-stdlib exact integer/rational verification of all families, independence, ranks, traces, K-theory and Grassmannian flag reductions, dimension-8 ambiguity formulas and disk obstruction, and height-4 cubic 10-partition bounds), and verifies byte-identical output against `verified.txt`.
