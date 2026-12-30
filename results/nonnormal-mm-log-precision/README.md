# General complex Schur and diagonalization at matrix-multiplication work and logarithmic precision

Computes both a backward-stable Schur factorization ($Q^*Q \approx I$, $A \approx Q T Q^*$ with $T$ strictly upper triangular) and a full polynomially conditioned backward-stable diagonalization ($A \approx V D V^{-1}$ with $\|V\|, \|V^{-1}\| \le \operatorname{poly}(n/(\epsilon p))$) of any complex contraction $A \in \mathbb{C}^{n \times n}$ (including defective, arbitrarily nonnormal, or clustered-spectrum inputs) via a finite-word randomized Las Vegas algorithm using:

- $n^{a + o(1)} \operatorname{polylog}(n / (\epsilon p))$ bit operations for any feasible short-integer matrix-multiplication exponent $a > 2$, and
- $O(\log(n / (\epsilon p)))$ working precision bits per normalized dyadic grid word.

This simultaneously matches the matrix-multiplication work order of Banks-Garza-Vargas-Kulkarni-Srivastava (FoCM 2023, which used $O(\log^4(n/\epsilon) \log n)$ mantissa bits) and the logarithmic precision order of Colbrook (`arXiv:2611.29923v1`, Nov 2026, which used $O(n^3 \log^2)$ cubic work), while also producing a full diagonalizer via triangular recursive reference resetting with strictly additive backward error across recursion depths.

- [Full proof, precision ledger, and primary literature comparison](PAPER.md)
- [Replay scope and notes](REPLAY.md)

## Reproduction

Requires Python 3 with the standard library only:

```sh
bash replay.sh
```

This checks `SHA256SUMS` and reproduces both `nonnormal-schur-mm-log-precision-replay.json` and `defective-eigensystem-and-mm-reduction-replay.json` byte-for-byte.
