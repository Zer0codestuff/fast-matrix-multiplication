# Exact one-star reuse is obstructed by the lower shadow

In the width-two literal bank, one natural attempted strict-linear
decoder groups the row-arm correction at each physical row and hopes
that only a constant number of different row stars occur there.
For a matching of size k and a row a matched to x, call
\(S=R_M\setminus\{x\}\) its row star (columns in that matching other
than its own matched column). These are the physical positions
used by the row-supported, mixed-lane error. The following
purely combinatorial result limits **exact reuse of whole row
stars** at polynomial-size matchings. It does not bound more
general arithmetic circuits or accumulation through many common
proper subsets.

Let t edge-disjoint matchings all have size k, and \(e=kt\).
Let \(D_a\) be the number of distinct row stars at row a among
these matchings (zero if it is unused). If \(k\ge e^\alpha\) for
fixed \(\alpha>0\), then for large e,
\[
      \sum_a D_a\ \ge\ \frac{e}{\lceil2/\alpha\rceil+1}.
\]
Thus on a regular affine graph with unbounded degree, almost
all polynomial-sized matching coverage cannot come from
one or any bounded number of exact row-star choices per row.
The conclusion holds with arbitrary memoization of identical
matching endpoint sets, and even without C4-freeness.

**Proof.** Group matchings by their k-element column set \(R\)
alone, with count \(c_R\). For each integer \(l\ge1\) put
\(\mathcal H_l=\{R:c_R\ge l\}\). For every \((k-1)\)-face \(S\)
of any one \(R\in\mathcal H_l\), at least \(l\) distinct rows
have S as a recurrent row star: their target in those \(l\)
matchings is the same column \(x\in R\setminus S\), so use of
the same row twice would repeat a requested edge. Hence, if
\(m_S\) is the number of rows which ever use S,
\[
 \sum_a D_a=\sum_S m_S
       \ \ge\ \sum_{l\ge1}|\partial\mathcal H_l|.
\]
Now use the real-parameter Kruskal–Katona lower shadow inequality:
if \(|\mathcal H|=\binom zk>0\) for \(z\ge k\),
\(|\partial\mathcal H|\ge\binom z{k-1}=|\mathcal H| k/(z-k+1)\).
Take \(j=\lceil2/\alpha\rceil\). For large e,
\(\binom{k+j}{k}\ge k^j/j!>e\); moreover every
\(|\mathcal H_l|\le t\le e\). Thus each z here is at most k+j
and \(|\partial\mathcal H_l|\ge|\mathcal H_l|k/(j+1)\).
Finally \(\sum_l|\mathcal H_l|=\sum_R c_R=t\). This proves the
bound. A more exact finite version uses the smallest j for which
\(\binom{k+j}{k}\ge t\), rather than the specified constant.

This does not show that summing each star separately is necessary:
an arithmetic compiler can reuse proper subsets or apply general
linear transformations. It does show whole-star caching alone
cannot be the explanation for a strict work improvement on that
regime. The argument is symmetric for the column arm.
