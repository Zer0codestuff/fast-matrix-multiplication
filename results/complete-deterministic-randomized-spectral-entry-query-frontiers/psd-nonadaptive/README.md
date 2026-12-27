# Sharp deterministic adaptivity separation for PSD spectral approximation

## 0. Scope and direct prior

Deterministic entry-query spectral approximation of arbitrary bounded positive semidefinite matrices, including correlation matrices, requires
\[
  \Theta(\min(n^2,n/\epsilon^2))
\]
nonadaptive queries, even if the output need only estimate the largest eigenvalue to absolute error \(\epsilon n\). This is in contrast to the optimal \(\Theta(\min(n^2,n/\epsilon))\) adaptive bound of the [companion PSD adaptive algorithm](../psd-adaptive/README.md). The separation is between two unrestricted deterministic output models, not between sparse and dense output formats. The lower bound holds already on real rational positive definite correlation matrices with smallest eigenvalue at least \(1/2\), for all \(n\ge3,\ 0<\epsilon\le1/8\), and for the unrestricted PSD class at \(n=2\) as well.

Bhattacharjee, Dexter, Musco, Ray, Sachdeva and Woodruff, [Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra, ITCS 2024](https://arxiv.org/abs/2305.05826), [published paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.13/LIPIcs.ITCS.2024.13.pdf), Theorem 1 supplies the nonadaptive PSD upper via a universal sparse mask. Its Theorem 3 bounds the number of nonzeros of a sparse *output*, and Theorem 11 gives a binary PSD adaptive query lower of order \(n/\epsilon\). The lower here is for *arbitrary outputs* on a fixed query pattern, including scalars, and thus is not the previously known sparse-output lower. Page 7 asks the companion adaptive upper attained by the preceding deterministic algorithm. Primary searches of 2025–26 work on this exact query model and on Nyström/entry-based spectral approximation located no equal-scope nonadaptive lower or previously established full adaptive gap. The newer Swartworth–Woodruff [2411.03227](https://arxiv.org/abs/2411.03227) and subsequent randomized eigenvalue/eigenvector sampling results use a distinct randomized model. No lower for randomized query patterns is claimed.

## 1. Two rational correlation completions of the same fixed query pattern

Fix any deterministic nonadaptive set of \(q\) physical entry queries. Regard the off-diagonal queried positions as undirected edges (ignore repeated entries and diagonal queries). The sum of vertex degrees is at most \(2q\). At least \(n/2\) vertices have degree at most \(4q/n\); choose that subset \(T\). Write \(t=|T|\), let \(H=I_t+\operatorname{Adj}(G[T])\), where \(G[T]\) is the induced queried graph, and let \(D=1+\lfloor4q/n\rfloor\). Every row of \(H\) has at most \(D\) ones, so
\[
 \|H\|_2\le D,\qquad (H^2)_{ii}\le D,\qquad
 |H|_{ii}=\big((H^2)^{1/2}\big)_{ii}\le\sqrt D.
\]
The last inequality is the Cauchy inequality applied to \((H^2)^{1/2}e_i\) and \(e_i\), and does not assume any sign of the individual off-diagonal entries of \(|H|\).

For rational inputs it suffices to approximate \(|H|\) from above by a rational matrix \(Q\) with \(0\preceq Q-|H|\preceq I\). Here is an explicit construction: initialize \(Q_0=D I_t\) and perform \(j=\lceil\log_2 D\rceil\) ordinary rational Newton steps
\[
 Q_{h+1}=(Q_h+H^2 Q_h^{-1})/2.
\]
Every \(Q_h\) is a positive definite rational symmetric function of \(H\), commutes with it, and on an eigenspace with \(s=|\lambda(H)|\) has scalar \(z>0,\ z\ge s\). The next value satisfies \(z'-s=(z-s)^2/(2z)\le (z-s)/2\); for \(s=0\) the value remains positive. Thus the asserted uniform error follows after \(j\) steps. For \(D=1\) even the initial value suffices. This is solely an explicit rational adversarial construction for the lower bound; no runtime claim for the Newton witness construction.

Set \(C=1+\lceil\sqrt D\rceil\), and on \(T\) define
\[
 M=(J_t+(Q-H)/2)/C,\qquad N=(Q+H)/(2C).
\]
Both are PSD. Their diagonals coincide, because \(J_t\) and \(H\) both have unit diagonal. Each diagonal is nonnegative and at most
\((\sqrt D+2)/(2C)\le1\). Extend both by zeros outside \(T\times T\), add the common nonnegative diagonal filler to make every diagonal 1, and finally replace both by their average with \(I_n\). Denote the resulting rational matrices \(A,B\). Both are positive definite correlation matrices with \(\lambda_{\min}\ge1/2\). PSD Cauchy bounds every entry magnitude by 1. Their difference is the padded \((J_t-H)/(2C)\), identically zero at every queried entry (including diagonals). Thus they give exactly the same nonadaptive transcript, irrespective of how those entries are processed by the algorithm.

## 2. Spectral separation and saturation

By construction the largest eigenvalue of \(M\) on \(T\) is at least \(t/C\), using the all-ones vector and \(Q-H\succeq0\). The largest eigenvalue of \(N\) is at most \((D+1/2)/C\), since \(Q\preceq |H|+I\) and both commute. Adding the common diagonal filler increases the latter by at most 1, and cannot decrease the former. Averaging with \(I_n\) halves the gap. It follows that
\[
 \lambda_{\max}(A)-\lambda_{\max}(B)
 \ \ge\ \frac{t-D-1/2}{2C}-\frac12.                         \tag{1}
\]
Suppose \(n\ge128,\ 1/n\le\epsilon\le1/128\), and \(q<2^{-24}\min(n^2,n/\epsilon^2)\). Then \(D\le1+4q/n\le1+2^{-22}n\), giving \(t-D-1/2>n/3\). Further
\[
 C=1+\lceil\sqrt D\rceil\le 3+2\sqrt{2^{-24}}/\epsilon.
\]
Consequently \(n/(6C)\ge\epsilon n/(18\epsilon+12\sqrt{2^{-24}})>6\epsilon n\), and (1) is strictly greater than \(2\epsilon n\) since \(\epsilon n\ge1\). The same transcript cannot approximate the largest eigenvalue of both. It follows that no implicit matrix approximation of the asserted error can be correct on both either, by the variational bound for the largest eigenvalue. The argument applies to arbitrary deterministic nonadaptive algorithms, with no restriction on computation after queries.

For \(\epsilon<1/n\), monotonicity at \(1/n\) gives the saturated \(n^2\) lower when \(n\ge128\). For \(1/128<\epsilon\le1/8\), a lower of order \(n\) suffices because \(1/\epsilon^2\le128^2\). For this range use the independent-set witness against the identity from the prior adaptive lower: if \(q<n/16\), an independent set \(I\) has size at least \(n^2/(n+2q)>8n/9\); average the padded PSD all-ones block (identity outside) with identity to keep minimum eigenvalue at least \(1/2\). It agrees with the identity on the fixed pattern, and its largest eigenvalue differs from 1 by \((|I|-1)/2>n/4\) for \(n\ge4\). For every \(2\le n<128\), the absolute constant in the query lower can be reduced so fewer than that bound means zero queries; then the same identity and \((I+J)/2\) have spectral difference \((n-1)/2>2\epsilon n\) except at \(n=2,\epsilon=1/8\), where equality holds. In this sole endpoint use \(I_2\) versus \(J_2\) for the unconstrained PSD class, or use two positive definite correlation witnesses with \(\lambda_{\min}\ge1/2\) at \(\epsilon<1/8\). At that exact endpoint the subclass admits a zero-query scalar estimate of \(5/4\); the asserted conditional subclass lower is thus meaningful asymptotically (or for \(n\ge3\)), while the unrestricted PSD lower holds for all \(n\ge2\).

The matching upper follows directly from the cited universal sparse PSD mask, using \(O(n/\epsilon^2)\) entries or reading the full matrix if cheaper; the upper output need not be PSD to match the unrestricted approximation task. A Hermitian mask approximation suffices for scalar eigenvalue estimation by Weyl. If desired, taking its positive part gives another PSD approximation with at most double the error (apply the original bound at \(\epsilon/2\)); no additional entry queries. Together with the adaptive PSD construction this identifies an actual \(1/\epsilon\) adaptivity benefit in the regime before saturation.
