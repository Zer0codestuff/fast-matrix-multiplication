# Deterministic integer determinant, Smith form and Hermite form in soft-O(n^2.589 h)

27 December 2026. For a square integer matrix $A \in \mathbb{Z}^{n \times n}$ with $H = \max(1, \max_{i,j}|A_{ij}|)$ and $h = \lceil \log_2(2 n H) \rceil$, we give a deterministic algorithm computing:

- the signed determinant $\det(A)$ (including $0$ on singular inputs),
- for nonsingular $A$, the complete integer Smith invariant factors $1 \le s_1 \mid \dots \mid s_n$ (including the largest invariant factor $s_n$),
- a reduced Smith massager $P$ and mutually inverse quotient maps $Y = A P \operatorname{diag}(1/s_i)$ and $L$ between $\mathbb{Z}^n / S \mathbb{Z}^n$ and $\mathbb{Z}^n / A \mathbb{Z}^n$,
- via the deterministic part of [Labahn and Storjohann, arXiv:2605.07784v1, May 2026](https://arxiv.org/html/2605.07784v1#S8), square row and column Hermite normal forms.

We report two deterministic bit-complexity bounds to separate the algorithmic reduction from external matrix-multiplication exponents:

- **Primary bound ($\widetilde O(n^{2.589} h)$):** Using the polynomial-product rectangular matrix-multiplication bounds over $\mathbb{Q}$ of [Amanov, van den Berg and Zuiddam, Corollary 4.17](https://arxiv.org/pdf/2610.30054#page=31) (see also [Uznański](https://arxiv.org/abs/2610.10494)), giving $\omega(1,1,x) \le 2$ for $x \le 1/2$ and $1 + x + 1/(4x)$ for $x \ge 1/2$. Balancing $3 - a$ against $2 + a + 1/(4 + 4a)$ yields limiting exponent $(13 - \sqrt{7})/4 + \varepsilon \approx 2.588562 + \varepsilon$ for any fixed $\varepsilon > 0$.
- **Classical-MM bound ($\widetilde O(n^{2.670} h)$):** Using only the older rectangular matrix-multiplication table of [Vassilevska Williams, Xu, Xu and Zhou, Table 1](https://arxiv.org/pdf/2307.07970#page=3), improving the repository's prior $\widetilde O(n^{2.687} h)$ bound ([deterministic-integer-smith-adaptive-triangular](../deterministic-integer-smith-adaptive-triangular/README.md)) purely by algorithmic reduction.

Three structural mechanisms drive the speedup:

1. **One wide base residue bank and binary delivery tree (§6.2-§6.3):** Computes all base residues once in $\widetilde O(n^W h)$, expands deletion columns in base $D = 2^T$ and moves long shifts into fractional rows `[D^s z_jt] mod Q` before bounded-precision products, retaining exact reduced vectors in the successful prefix so expensive bottom inspections happen at most $n + k$ times.
2. **One wide rebuild per join level with delayed triangular actions and truncated top-$s$ joins (§7.1-§7.2):** Applies all preceding deletions on a join level via a unit-triangular solve `(I - strictLower(U_0 V_0)) Z = U_0 Y_0` over each node's small composite ring $\mathbb{Z}/q$, and extracts only top-$s$ sections ($s = k + 1$).
3. **Single-batch terminal panel and nested-modulus bucket products (§7.3, §8.3, §9):** Lowers the threshold at the root from $2^T$ to $2^L$ without further online borders, computes $|\det A|$ via $|G(B)/M G(B)| / \prod_{\text{term}} \gcd(d_i, M)$, and evaluates high quotient maps in $\widetilde O(n^\tau h)$ via dyadic column/modulus bucketing.

- [Main proof, both exponent schedules and Hermite corollary](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`846` Smith and map replays, `833` fixed-prime primary lists, `129` singular 2x2 inputs, `5,330` cached decisions, `489` shifted delivery products, `108` top-$s$ truncations, `44` bucket products, `8` wide modular recurrences, nonzero strict triangular interactions, and shared terminal primes; refuses `-O` and `-OO`).

Scope and limits: neither schedule reaches $2.55$ or deterministic matrix-multiplication time $\widetilde O(n^\omega h)$ (the open problem of [Labahn and Storjohann, §11, (109)](https://arxiv.org/html/2605.07784v1#S11)). Full unimodular Smith multipliers and singular normal forms are not claimed. The verifier checks finite algebraic identities and small-threshold replays rather than benchmarking fast multiplication primitives.
