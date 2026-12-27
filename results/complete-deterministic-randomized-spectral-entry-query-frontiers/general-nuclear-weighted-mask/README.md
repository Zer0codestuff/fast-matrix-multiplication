# Log-free deterministic universal sparse-output spectral approximation of general matrices

## Theorem and provenance

For every \(n\ge1,\epsilon\in(0,1/8]\) there exists a fixed nonnegative, real symmetric mask \(S\) of at most
\[
 O(\min(n^2,n/\epsilon^4))
\]
nonzeros, independent of the input, such that EVERY real or complex matrix \(A\) of order \(n\) with entry magnitudes at most 1 satisfies
\[
 \Vert A-A\circ S\Vert_2\ \le\ \epsilon\max(n,\Vert A\Vert_*).
\]
Here \(\circ\) is entrywise multiplication and \(\Vert A\Vert_*\) the nuclear norm. This is the literal sparse Hadamard output; after the mask is prepared, both its entry-query and arithmetic cost are linear in mask size, and symmetry/Hermitian structure is preserved. The mask itself can be constructed deterministically in polynomial time once for each \(n,\epsilon\) by known weighted graph sparsification; no near-query-time mask preprocessing or measured hardware claim is made.

This strengthens Theorem 4 of Bhattacharjee, Dexter, Musco, Ray, Sachdeva and Woodruff, [Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra, ITCS 2024](https://arxiv.org/abs/2305.05826), [published PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.13/LIPIcs.ITCS.2024.13.pdf), which uses \(O(n\log^4(1/\epsilon)/\epsilon^4)\) nonzeros via a dyadic truncation. Their original mask has uniform positive nonzero weights; ours permits nonnegative nonuniform weights. The [companion general-matrix query lower and completion upper](../general-completion/README.md) give the sharp order even for arbitrary adaptive deterministic outputs. Here we explicitly use the companion proof's logarithmic Cauchy Fourier truncation lemma, but extend its completion-only bound to the actual sparse Hadamard output via positivity of the mask and a second nuclear-norm estimate on the discarded rank-one tail. Weighted Batson–Spielman–Srivastava graph sparsification is a known mask construction primitive and receives full credit. Recent primary searches of the exact 2024 theorem, deterministic universal spectral sparsification, 2025–26 arXiv/GitHub and log-free upper bounds found no equal-scope general matrix result. No uniform nonzero-weight requirement or change to ordinary matrix multiplication exponent is asserted.

## Proof

Let \(J\) be the all-ones matrix. Suppose \(S\ge0\) entrywise and \(E=J-S\) has \(\Vert E\Vert_2\le\delta n\). Fix arbitrary complex unit vectors \(x,y\), and set \(u_i=|x_i|,v_j=|y_j|\). For \(L>0\), define the real nonnegative matrix \(B_0\) by
\[
 (B_0)_{ij}= \begin{cases}
 L\exp(-|\log(u_i v_j/L)|),&u_iv_j>0,\\
 0,&u_iv_j=0.
 \end{cases}
\]
Thus \(B_0\) is precisely \(uv^T\) whenever the corresponding product \(u_iv_j\le L\), and equals \(L^2/(u_i v_j)\) otherwise. Set \(R=uv^T-B_0\). Entrywise, \(R\ge0\) and \(R_{ij}\le (u_i v_j)^2/L\); hence
\[
 \sum_{ij}R_{ij}\le 1/L.                                     \tag{1}
\]
Let \(B\) denote \(B_0\) with the phases of \(xy^*\) restored on nonzero entries. The elementary Fourier identity
\[
 e^{-|s|}=\int_{\mathbb R}e^{i\theta s}\,\frac{d\theta}{\pi(1+\theta^2)}
\]
gives two norm bounds simultaneously. For \(E\circ B\), each integrand is \(L\) times \(E\) multiplied on left and right by diagonal contractions: phases, powers \(u_i^{i\theta},v_j^{i\theta}\) and \(L^{-i\theta}\) have modulus one when nonzero, and absent coordinates have diagonal zero. Thus
\[
 \Vert E\circ B\Vert_2\le L\Vert E\Vert_2.
\]
For \(B_0\) itself, each integrand is \(L\) times an outer product of vectors with entries of modulus at most one. Its nuclear norm is at most \(Ln\). Integration (a probability measure) and the triangle inequality therefore give
\[
 \Vert R\Vert_*\le\Vert uv^T\Vert_*+\Vert B_0\Vert_*\le 1+Ln.   \tag{2}
\]
The integrals are proof identities only; there are no Fourier operations in the matrix approximation algorithm.

Evaluate the Frobenius dual pairing on the rank-one unit test \(xy^*\). The retained term obeys
\[
 |\langle A,E\circ B\rangle|\le L\delta n\Vert A\Vert_* .
\]
For the discarded term it is essential that \(S\ge0\) entrywise, so \(|E|\le J+S\) entrywise. Since \(|xy^*-B|=R\),
\[
 \begin{split}
 |\langle A,E\circ(xy^*-B)\rangle|
 &\le \Vert A\Vert_\infty\,\langle J+S,R\rangle\\
 &\le \Vert A\Vert_\infty\left(2/L+\delta n(1+Ln)\right).
 \end{split}
\]
Here \(\Vert A\Vert_\infty\) means maximum absolute entry. The second inequality follows from \(J+S=2J-E\), (1), (2) and nuclear/operator duality; no sign bound on \(E\) or cancellation assumption is imposed. Taking the supremum over \(x,y\) yields the universal inequality
\[
 \Vert E\circ A\Vert_2
 \le L\delta n\Vert A\Vert_*+
       \Vert A\Vert_\infty(2/L+\delta n(1+Ln)).                \tag{3}
\]
For complex matrices the entrywise absolute tail is unchanged by phases and the dual pairing uses the complex adjoint; since \(E\) is real, \(E\circ A\) has exactly the displayed decomposition. Set \(L=8/(\epsilon n)\) and \(\delta=\epsilon^2/64\); (3) is at most
\[
 (\epsilon/8)\Vert A\Vert_*+
   (\epsilon/4+\epsilon/8+\epsilon^2/64)n
 \le \epsilon\max(n,\Vert A\Vert_*)
\]
with strict slack whenever the right side is positive.

It remains to ensure an actual sparse nonnegative mask. By the classical weighted BSS graph theorem take \(K\) a Laplacian of a nonnegative weighted graph with \(O(n/\delta_0^2)\) edges that satisfies
\[
 (1-\delta_0)(nI-J)\preceq K\preceq(1+\delta_0)(nI-J),
 \qquad\delta_0=\delta/2.
\]
Define \(S=nI-K/(1+\delta_0)\). Its off-diagonal entries are nonnegative edge weights divided by \(1+\delta_0\); every diagonal is at least 1 since the diagonal of \(K\) is at most \((1+\delta_0)(n-1)\). Also
\[
 \|J-S\|_2=\left\|K/(1+\delta_0)-(nI-J)\right\|_2
 \le\frac{2\delta_0}{1+\delta_0}\,n\le\delta n.
\]
The mask uses only \(n\) diagonal entries and the actual edges (two symmetric positions each). If \(O(n/\delta_0^2)\) exceeds the full-matrix size, simply use \(S=J\). The approximation itself only reads the entries in the support of \(S\), multiplying each by its fixed weight. No dense completion or spectral calculation of the unknown input is required.

For comparison, when \(A\succeq0\) the original PSD Schur-product proof attains \(O(n/\epsilon^2)\) universal sparse nonadaptive mask size. The companion PSD adaptive low-rank algorithm attains \(O(n/\epsilon)\) actual queries but is not a universal sparse mask. The present general-matrix theorem, together with the companion adaptive lower, resolves the general deterministic query frontier without logarithms and without giving up the sparse-output guarantee.
