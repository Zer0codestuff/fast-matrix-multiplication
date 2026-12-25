# Complete symmetric semidefinite pencil with exact infinite chains and relative finite eigensystem at the matrix multiplication bit rate

December 25, 2026.

**Theorem.** For arbitrary explicit real fixed-grid symmetric \(H\) and symmetric positive semidefinite \(G\), without a regular-pencil promise and allowing \(G\) singular, determine the exact common-kernel block, every size-one and size-two elementary block at infinity, their multiplicities (including simple-infinity signs), and all real finite generalized eigenvalues to individual relative accuracy with exact sign and zero tags. Return one invertible finite represented simultaneous reducing frame \(P\) such that
\[
 P^T G P=\operatorname{diag}\left(G_f,0,\begin{bmatrix}0&0\\0&M_i\end{bmatrix},0\right),
 \quad
 P^T H P=\operatorname{diag}\left(H_f,H_\infty,\begin{bmatrix}0&M_i\\M_i&0\end{bmatrix},0\right).
\]
Here \(G_f\) and \(M_i\) are near identity positive definite, the simple-infinity form \(H_\infty\) is near a diagonal exact signature, and
\[
 H_f=\Lambda_f+|\Lambda_f|^{1/2}E_f|\Lambda_f|^{1/2},\qquad \|E_f\|\le\epsilon .
\]
All indicated block cross terms are **exactly zero**, including common-kernel blocks. The infinite chains satisfy literal \(GX_i=0,\ HX_i=GY_i\), and the finite nonzero bank has the literal matched identity \(HY_{f,+}=GZ_f\Lambda_{f,+}\), with arbitrarily accurate paired normalized \(G\)-energy frames and true relative-cluster angular correspondence. Finite zero modes have actual zero residual and exact zero cross terms. No numerical rank threshold or near-infinity guess is used to classify the singular structure.

Actual bit preprocessing: \(\widetilde O(n^a(b+p))\), where \(a\) is an admitted fixed-slack exact bounded-integer matrix multiplication exponent, \(b\) ordinary input bit height plus logarithmic dimension overhead, and \(p\) logarithmic requested precision (include the stated relative-gap guard where appropriate). Certified Las Vegas rank machinery. In particular use the published [SODA25 arithmetic bound](https://arxiv.org/abs/2404.16349) \(2.371339\) or the named late-2026 [all-ring \(9/4\) source](https://github.com/selanavot/omega_le_nine_quarters_all_rings), with fixed slack. No extra polynomial dependence on original numerical condition numbers. No new ordinary MM exponent.

The construction uses the exact quotient of the graph constraint \(Hx=Gy\) by its null mass. A PSD normalization and short-grid Schur-complement embeddings recover the graph's high-relative spectrum: finite modes have joint magnitudes \((1,\lambda^2,\lambda)/(1+\lambda^2)\); each size-two infinity block contributes the exact endpoint \((0,1,0)\), and a size-one infinity block disappears from the quotient. The endpoint graph bank thus gives actual length-two chains; exact algebraic gauge and simultaneous reducing projections isolate those chains, the signed nondegenerate restriction on the mass kernel, and the finite block. It extends the previous [signed definite-pencil result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/b6f7e1ae68ec2589fc62ac3576e4c36c900853ca/results/complete-relative-signed-definite-pencil) to ALL real symmetric pencils with PSD mass, even pencils that are singular and have nonsemisimple infinity. No diagonalizable-pencil assumption.

Classical Hermitian-pair canonical form, symmetric-definite and semidefinite pencil solvers, Schur elimination and generalized spectral perturbation are credited. See [the full proof](PROOF.md), including Fix–Heiberger 1972, Lancaster–Rodman 2005, Stewart's dense semidefinite spectral transformation, and recent 2025–26 work. The novelty is the exact represented **constructive** structure and high-relative actual-bit interface, not the abstract canonical form.

**Output interface:** finite factor expressions, with a constant-depth set of bounded-condition exact matrix inverses, compact scalar scales and actual variable-height dyadic banks. No promise of individually expanded long rational or independently rounded Euclidean coordinate frames, nor arbitrary cheap subsequent evaluation. Defective infinite chains are returned literally; finite angular error is measured in \(G\)-energy in the finite part. Mass must be PSD (possibly zero), with ordinary fixed-grid input. No arbitrary indefinite mass or general nonsymmetric pencils, no independently compact-exponent dense input theorem, no hardware claim.

## Exact replay

Requires Python 3.10+ and Bash. Run **bash replay.sh**. Nine exact rational controls, including mixed signs, reciprocal modes, all-zero pencils, common kernels, simple and size-two infinity blocks, a genuine multiple-chain case and a case with all three regular block classes simultaneously. Replays test literal graph, Schur, chain, gauge and simultaneous projection identities, exact physical invertibility, relative finite signed form and actual paired residual. These fixtures are independently reviewed finite algebraic proof controls, not timing or full recursive spectral solver implementations.
