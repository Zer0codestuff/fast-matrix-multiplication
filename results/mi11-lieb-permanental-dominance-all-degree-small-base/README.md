# All-Degree Absolute Monomial Dominance and Lieb Permanental Inequality for Small-Base Groups (MI-11)

All-degree analytic capacity theorem and infinite-family resolution of **OpenProblemsInNLA MI-11** (Lieb's permanental dominance conjecture) for every permutation group of base density at most `1/5`.

## Headline Results (`PROOF.md`)

For a complex Hermitian PSD matrix `A` of arbitrary order `n` and `g in S_n`, write `m_g(A) = prod_i A_{i, g(i)}`. The base density `beta(H)` of `H <= S_n` is the least `b` admitting a probability distribution on bases `B` of `H` with `P(i in B) <= b` for every point `i`.

1. **Theorem 3 (All-Degree Exponent-5 Capacity Inequality):** For every complex correlation matrix `A` of arbitrary order `n` (with NO upper bound on `n`, lifting Peng and Wu's `n <= 32` restriction) and `W_ij = |A_ij|^5`,
   `inf_{z > 0} prod_i (W z)_i / z_i <= (per A)^5`.
   Proved by induction on `n` via variational block removal (`Phi_W`), star permanent lower bounds, Karamata/Abel majorization comparison, two analytic tail regimes (`0 < s <= 1/10` and `s >= 143/12`), and 162 exact rational-interval cells covering `[1/10, 12]` with uniform margin `< 9/10`.
2. **Theorem 1 (All-Degree Absolute Monomial Dominance):** For every `n >= 1` and every `H <= S_n` with `beta(H) <= 1/5`, and every complex Hermitian PSD matrix `A` of order `n`,
   `sum_{h in H} |m_h(A)| <= per(A)`.
   This implies Lieb's permanental dominance for `H`, every subgroup of `H`, every character, and every finite-dimensional unitary representation (`sum_{h in H} m_h(A) rho(h) <= per(A) I`).
3. **Corollary 2 (Infinite Non-Solvable and Intransitive Families, All Degrees):** Covers all centralizers whose centralizing orbits have size `>= 5`; all wreath products `K wr S_m` for arbitrary `m` (non-solvable for `m >= 5`, with NO block-size growth in `m`) where `K` is either any regular group of order `>= 5` (including `C_d wr S_m` for `d >= 5`) or any nontrivial transitive group of degree `d >= 5` with base size `<= d/5` (such as Frobenius groups `d >= 10` and `PGL(2, q)` for `q >= 16`); coset actions with `|N_G(U) : U| >= 5`; normalizers of `r`-generated semiregular groups `K` with `m` orbits and `|K| >= 5(1 + r/m)`; and arbitrary direct/subdirect products of these.
4. **Sharpness Counterexample (Section 5):** Four equiangular lines in `C^2` (`A = I + C/sqrt(3)`) have `per(A) = 8/3 < 4/3 + 8/(3 sqrt(3)) = sum_{g in A_4} |m_g(A)|`, showing the base-density threshold `1/5` cannot be raised to `1/2` (and exponent-2 capacity fails with `4 > 8/3`).

## Verification and Replay

```sh
bash replay.sh
```

`replay.sh` checks `SHA256SUMS`, confirms `python3 -IBO verify.py` and `python3 -IBOO verify.py` both exit with code `2`, runs `python3 -IB verify.py` (411 pure-rational stdlib checks with zero floating-point decisions: 128-bit rational enclosures, 162 capacity cells, both analytic endpoints, exact order-4 sharpness witness, group base-density verifications, and 24 integer Gram spot checks), and verifies byte-identical output against `verified.txt`.
