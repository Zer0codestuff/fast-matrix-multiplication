# Exact Dimensions of Border-Subrank Tensor Loci via Flags and Finite Jets (TR-30)

Characteristic-free exact dimension theorems, rectangular constructions, and finite determinant characterization for **OpenProblemsInNLA TR-30** (exact dimension `dim X_r^{(n_1, ..., n_k)}` of tensor loci with prescribed minimum border subrank `Q_under(T) >= r` over any algebraically closed field `F`).

## Headline Results (`PROOF.md`)

Let `k >= 3`, `1 <= r <= min_i n_i`, `N = prod_i n_i`, `d_i = n_i - r`, `D = sum_i d_i`, `f = k binom(r, 2)`, and `c = sum_{a=1}^r a^{k-1} - r - f` (`c = r(r - 1)(r - 2)/3` for `k = 3`).

1. **Universal Flag Lower Bound on Codimension and Exact Square-Format Resolution (Sections 1-3):** Over every algebraically closed field `F` of arbitrary characteristic,
   `codim_V(X_r) >= max(0, c - r D)`.
   In every equal (square) format `n_1 = ... = n_k = r` (maximal border subrank), **equality holds exactly**:
   `codim_V(X_r) = c = sum_{a=1}^r a^{k-1} - r - k binom(r, 2)`
   in every characteristic (proved via finite-jet lifting, tangent-corrected flag upper bounds, diagonal-stabilizer torus specialization to coordinate flags, cyclic alphabet packing, and preferred-position Jacobian minors). This supplies a full characteristic-free proof matching the maximal equal-format bound announced without proof in Draisma's September 2026 abstract, and shows that BCDR Theorem 3's printed numerical bound is strictly loose in every format (with leading gap `(1/k - 1/k^k) r^k` in square format).
2. **Exact Rectangular Infinite Families (Sections 4-5):** Equality `codim_V(X_r) = max(0, c - r D)` holds in every characteristic for:
   - `k = 3` and `r >= D + 8` (allowing all three `d_i > 0` simultaneously via deletion-independent simplex tails and three positive pivots);
   - `k >= 4` and `max_i d_i <= a^{k-3} (r - 2 - a)` for any integer `1 <= a <= r - 3` (via disjoint cyclic-successor negative normal lines);
   - Single growing mode (`d` extra dimensions in one mode): `d <= r^{k-2} - 1 - (k - 2)(r - 1)` (extended to `d <= r - 2` for `k = 3`) and `d >= sum_{i=1}^r i^{k-2} - 2r + 1` (density threshold `~ r^{k-1}/(k - 1)`);
   - All formats with `(k = 3, r <= 3)` or `(k = 4, r <= 2)`.
3. **Exact Equal Three-Way Dimensions for `r <= 10` and Generic Border Subrank for `n <= 20` (Section 5):** Exact integer Jacobian determinant certificates achieving `gcd = 1` across all 13 floor/ceiling pairs `(r, d)` for `3 <= r <= 10` prove `codim_V(X_r^{(n, n, n)}) = max(0, r(r-1)(r-2)/3 - 3 r (n - r))` for every `n >= r` and every `r <= 10` in every characteristic. Consequently, for every `1 <= n <= 20` and every algebraically closed field `F`, the generic border subrank of `F^n tensor F^n tensor F^n` is **exactly `floor(sqrt(9n + 7)) - 3`**.
4. **Finite Determinant Formula for Arbitrary Formats and Characteristics (Section 6):** Expresses `dim X_r^{(n_1, ..., n_k)}` in any characteristic `p` as a finite maximum of rank tests via effective Nullstellensatz degree bounds and integer minor gcds, giving an explicit finite set of potentially exceptional primes for each format.

## Verification and Replay

```sh
bash replay.sh
```

`replay.sh` checks `SHA256SUMS`, confirms `python3 -IBO verify.py` and `python3 -IBOO verify.py` both exit with code `2`, runs `python3 -IB verify.py` (exact integer determinant gcds achieving `gcd = 1` on all 13 equal-triple cases up to `385 x 385` minors, cyclic packing, stabilizer/flag/fiber checks, binary 4-way sign chambers, unit-pivot and mod-2/3/127 Jacobian checks for rectangular families), and verifies byte-identical output against `verified.txt`.
