# Width-sixteen rectangular border-rank reduction and four-step obstruction

26 December 2026. This is a partial structural reduction for the geometric border rank of $\langle 2, 2, 16 \rangle$ over an algebraically closed field of characteristic zero or greater than three. It does **not** establish a new unconditional rank record; the benchmark $48 \le \underline R(\langle 2, 2, 16 \rangle) \le 51$ of [Landsberg and Ryder](https://arxiv.org/pdf/1509.08323#page=3) remains unchanged.

- **Reduction theorem:** If $\underline R(\langle 2, 2, 16 \rangle) \le 48$, the Harder-Narasimhan filtration of the extremal degeneration sheaf on the Segre quadric is reduced from `9` moment-admissible slope profiles (`1,406` slope lists, `17` degree lists) to a single profile `2, 6, 8` with factors $H, I_B(-1,-1), I_C(-3,-3), I_J(-4,-4)$, $B \supseteq C$, and finite-scheme lengths $(h, p, q, d) \in \{(0,1,0,1), (0,1,1,0), (0,2,0,0), (1,1,0,0)\}$ (excluding pure bundle filtrations).
- **Four-step extension obstruction (characteristic $\ne 2$):** No four-step filtered sheaf on $\mathbf P^3$ exists with graded factors $T(0,0), T(1,2), T(3,2), T(4,4)$ (or its transpose) and all three consecutive normal maps nonzero; four-chart torus compatibility gives determinants $8$ and $-8$, eliminating the `3, 5, 8` profile.
- **Sharpness construction:** An explicit coherent four-step sheaf on $\mathbf P^3$ (fourth-chart determinant $\pm 6$) realizes all three nonzero normal maps for the residual distribution $(1,1,0,0)$, demonstrating that normal-chain compatibility alone cannot rule out the final profile without using global generation of the generic fiber.

- [Full proof and sharpness construction](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -B verify.py` byte-for-byte against `verified.txt`.
