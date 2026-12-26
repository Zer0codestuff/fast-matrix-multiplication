# Deterministic subcubic integer Smith form, determinant and Hermite form

26 December 2026. For a nonsingular integer matrix $A \in \mathbb{Z}^{n \times n}$ with $H = \max(1, \max_{i,j}|A_{ij}|)$ and $h = \lceil \log_2(2 n H) \rceil$, we give a deterministic algorithm using $\widetilde O(n^{\tau + 1/2} h)$ bit operations (for any fixed available rational matrix-multiplication exponent $2 < \tau < 5/2$, e.g. $n^{2.873} h$ at $\tau = 2.373$) that computes:

- the complete integer Smith invariant factors $1 \le s_1 \mid \dots \mid s_n$, the signed determinant and a good odd prime avoiding it;
- a reduced Smith massager $P$, the integral matrix $Y = A P S^{-1}$ and $L$ with row $i$ reduced modulo $s_i$ ($S = \operatorname{diag}(s_i)$), where $Y$ and $L$ are mutually inverse maps between $\mathbb{Z}^n / S\mathbb{Z}^n$ and $\mathbb{Z}^n / A\mathbb{Z}^n$;
- as a corollary via the deterministic portions of [Labahn and Storjohann, arXiv:2605.07784v1 (May 2026)](https://arxiv.org/html/2605.07784v1#S8), the square row or column Hermite normal form in the same deterministic subcubic bound $\widetilde O(n^{\tau + 1/2} h)$.

This breaks the cubic $n^3$ barrier deterministically across signed integer determinant, integer Smith normal form and square Hermite normal form, improving on [Reuter, arXiv:2608.21932](https://arxiv.org/abs/2608.21932) ($\widetilde O(n^{\omega(2)} h)$ for deterministic determinant) and [Li, Hexagon 2612.07964v1 (25 Dec 2026)](https://hexagonmath.org/pdf/2612.07964v1) ($\widetilde O(n^3 h)$ for deterministic inverse and determinant). The main theorem (Sections 2 to 8) uses only standard fast integer arithmetic and [Storjohann's thesis, Lemma 7.14 and Corollary 7.15](https://cs.uwaterloo.ca/~astorjoh/diss2up.pdf); none of Li's main theorems are assumed.

The algorithm combines mixed column/Horner-row linearization, implicit high-order lifting $U D_{2t+1} = I - X^{2t+1} R_{2t+1}$, batch digit-expanded queries of size $k = \lceil \sqrt{n} \rceil$ at precision $w = O(k h)$, arbitrary (non-split) cyclic-subgroup removals in decreasing divisibility order, a binary exponent-certification tree giving $M \le 2^{k h}$, thin high-order recovery $[M A^{-1}] = [C W]$, deterministic bordered prime search, and a bitonic divisibility-sorting network for the compact quotient maps.

- [Main proof, bit-complexity accounting and Hermite corollary](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (`27,904` Smith lists, `29,632` two-way quotient-map checks, `12,209` modular image checks, `2,117` bordered identities, `2,368` lifting decisions, `551` unwanted-prime-component tests and `3` mixed digit expansions).

Scope and limits: the bound still leaves a factor of $\sqrt{n}$ relative to $\widetilde O(n^\tau h)$, does not output full unimodular multipliers, and the verifier checks exact algebraic identities using elementary arithmetic rather than benchmarking fast primitives.
