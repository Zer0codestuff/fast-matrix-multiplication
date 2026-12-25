# Complete high-relative symmetric definite-pencil eigensystem at the matrix multiplication bit rate

December 25, 2026.

**Theorem.** For arbitrary explicit real fixed-grid symmetric \(H\), including indefinite or singular \(H\), and positive definite \(G\), compute all generalized eigenvalues of \(Hx=\lambda Gx\) to individual relative accuracy, their exact signs and exact zero multiplicity, and a shared represented basis \(Y\) with matched generalized cluster frames and
\[
  \|Y^TGY-I\|_2 \le \epsilon,\qquad
  Y^THY=\Lambda+|\Lambda|^{1/2}E|\Lambda|^{1/2},\quad
  \|E\|_2\le\epsilon .
\]
Zero modes have actual zero residual and exact zero cross terms. For all nonzero modes there is an actual represented paired bank \(Z\) with the literal identity \(HY_+=G Z\Lambda_+\), both banks near-isometric in the \(G\) metric and \(\|G^{1/2}(Y_+-Z)\|\le\epsilon\). The signed relative congruence, not simply normwise/chordal backward stability, is the operative guarantee. The signed reconstruction in the normalized metric also has an exact near-identity congruence witness.

Actual bit preprocessing is \(\widetilde O(n^a(b+p))\), for an admitted fixed-slack exact bounded-integer matrix multiplication exponent \(a\), ordinary input bit height \(b\) plus logarithmic dimension overhead, and logarithmic requested accuracy \(p\) (include the stated relative-gap-resolution guard). Deterministic if \(H\) nonsingular; otherwise certified Las Vegas rank acquisition. In particular use the published [SODA25 arithmetic bound](https://arxiv.org/abs/2404.16349) \(2.371339\) or the named late-2026 [all-ring \(9/4\) source](https://github.com/selanavot/omega_le_nine_quarters_all_rings), with fixed slack. No dependence polynomial in the numerical condition numbers of \(H,G\). No new ordinary MM exponent.

The construction embeds the exact graph constraint \(Hx=Gy\) into an ordinary integer positive mass normalization. It forms bounded short symmetric Schur embeddings of the exact rational restricted graph metrics; high-relative low-bank extraction recovers the small modes without expanding long rational coefficients. Sign projectors in the commuting normalized graph coordinate separate opposite signs even when magnitudes coincide or are reciprocal. Literal graph identities and the paired relative form comparisons yield the \(G\)-normalized physical frame. This removes the indefinite-numerator exclusion from the preceding [simultaneous relative PSD pair and GSVD result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/3bc6381db78424c4f08511203e46b0526cf78d53/results/relative-dense-matrix-functions-and-generalized-pencil-frames), using the independently-reviewed [high-relative signed integer eigensolver](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/a9b2d1a1c5bac69c7498754074fc9c2d003e605b/results/matrix-multiplication-rate-relative-spectral-decomposition).

Classical symmetric-definite generalized eigensolvers, relative perturbation theory, Schur complements and PSD normalization are credited explicitly in [the proof](PROOF.md). The latest primary comparisons include *Structured Divide-and-Conquer for the Definite Generalized Eigenvalue Problem* (2025) and 2026 relative-gap and partial-GSVD algorithms; the theorem does not claim novelty of standard Cholesky/QZ or their additive backward stability.

**Output interface.** Actual generalized frames are finite factor expressions, with a constant-depth set of uniformly conditioned exact inverse operations on bounded matrices and actual variable-height dyadic factors, not individually expanded physical rational eigenvector coordinates. Exact eigenvalue labels in the paired identities are signed quotients of compact dyadics, with ordinary compact relative approximations also available. Positive definite \(G\) is essential for this theorem, no general regular nonsymmetric or singular/indefinite mass pencil or arbitrary independently encoded dense floating point input claimed. No hardware claim.

## Exact replay

Requires Python 3.10+ and Bash. Run **bash replay.sh**. The fixture checks literal graph and rational Schur identities, actual low-bank extraction on signed and singular examples, relative forms, opposite-sign mixed clusters and reciprocal magnitudes, exact signed zero support, \(G\)-energy aligned banks, and the actual paired residual. It is an exact finite proof control, not a practical implementation or timing benchmark of the asymptotic adaptive solver. The proof and replay received independent hostile audits.
