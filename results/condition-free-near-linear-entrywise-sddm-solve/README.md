# Condition-free near-linear entrywise solution of floating SDDM systems

**Theorem (one nonnegative right-hand side).** Let $L$ be a nonsingular symmetric diagonally dominant M-matrix with $n$ rows and $m$ explicitly stored nonzeros. Its entries and the entries of $b\geq 0$ are exact compact dyadics, each represented by an integer significand and a binary-encoded signed exponent, of at most $\ell$ bits. For $0<\varepsilon,\delta<1/2$, the algorithm returns a compact dyadic vector $y$ such that, with probability at least $1-\delta$,

$$
 (1-\varepsilon)(L^{-1}b)_i\leq y_i\leq (L^{-1}b)_i\qquad\text{for every }i.
$$

Thus zeros are exact on the successful event. The total bit work and storage are

$$
 (m+n)\,\operatorname{poly}\bigl(\ell,\log(n/\delta),\log(1/\varepsilon)\bigr).
$$

The polynomial is absolute. **There is no factor depending on numerical exponent spread, the ordinary condition number, or even its logarithm.** For polylogarithmic encoded input widths and inverse-polynomial accuracy and failure probability this is $O((m+n)\operatorname{polylog}n)$ actual bit work, including reading the sparse input and writing the solution. This is a randomized single-solve theorem, not a dense inverse or a measured performance result.

## Comparison

[Farfan, Ghadiri and Yang, STOC 2026, arXiv:2511.16570v1](https://arxiv.org/html/2511.16570v1), Theorem 1.1, obtain almost-linear entrywise solution for bounded fixed-point inputs with a $2^{O(\sqrt{\log n})}$ overhead. Section 4 asks for a polylogarithmic overhead and leaves floating inputs for future work. The theorem above addresses both questions for a single nonnegative RHS. Their probability distance, cover interface and threshold-decay framework are credited. The near-linear sparse **normwise** algorithm used as a primitive is classical; no unresolved matrix multiplication or spectral hypothesis is needed.

[Ghadiri, Nguyen and Yang, SODA 2026, arXiv:2504.19054v2](https://arxiv.org/html/2504.19054v2), Theorems 1.1–1.2, establish the cubic floating all-pairs inverse comparator and its conditional APSP barrier. Computing all columns by the present theorem has an additional factor of $n$; the inverse barrier is not bypassed.

## Proof

- [COVER.md](COVER.md) proves a polylogarithmic padded cover for the implicit Green probability metric. Random geometric shifts and positive inverse actions on bit-separated labels avoid inspecting all inverse entries. Its final mathematical section combines the three proofs.
- [THRESHOLD.md](THRESHOLD.md) develops scale-elimination and visit charging for arbitrary exponent spread. Only the local additive partial-solve matrix is quantized; the actual small edge weights remain in every boundary update. The original condition-dependent estimate is superseded by the next reduction.
- [CAPPING.md](CAPPING.md) proves that a bottleneck-based cap of large edges preserves every nonnegative solution coordinate relatively. Positive diagonal scaling then produces a compact, polynomially conditioned SDDM instance without needing an estimate of the original condition.

The mathematical proof sections received independent adversarial review before release. The standard-library exact finite controls are included unchanged; they check the constituent identities, inequalities and failure cases, not the asymptotic complexity or hardware speed.

## Reproduce

Run bash replay.sh from this directory. The script validates the manifest and compares all three independently generated exact outputs, byte for byte, to their pinned JSON fixtures.

**Scope:** nonsingular SDDM, nonnegative RHS, relative entrywise approximation. No signed-RHS cancellation, arbitrary directed M-matrix, exact rounding at midpoints, all-pairs inverse speedup, ordinary square matrix multiplication exponent, or hardware claim.
