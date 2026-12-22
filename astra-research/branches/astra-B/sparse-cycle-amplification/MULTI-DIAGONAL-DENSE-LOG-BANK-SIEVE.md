# Separate dense rank-only tightening: O(n²/log n) overhead

This tightens the lower order of the independent dense argument by
an elementary subspace second moment. It is not needed for the
explicit efficient-grid algorithm or the affine-incidence theorem.
The argument proves existence of finite exact signed-ternary circuits;
a complete search for the near-optimal direction certificates is not
claimed polynomial.

Let G=F₃^h, n0=3^h. Put k=3^d, the greatest power of 3 at most h/4
for large h. Choose a set S of difference types by independent
Bernoulli density 1/k. For fixed t let X_t count d-dimensional
subspaces V with t+(V\{0})⊆S. There are (M=binom h d_3) such
subspaces. The mean is (M·k^{-(k-1)}). For two d-subspaces whose
intersection dimension is j, the normalized joint probability is
(k^{3^j-1}), since their punctured coefficient sets intersect in
exactly (3^j-1) places. For fixed V, the fraction of subspaces W
with intersection dimension j is
```text
  frac{binom d j_3 binom{h-d}{d-j}_3 3^{(d-j)^2}}
       {binom h d_3}
  ≤ C,3^{-j(h-2d+j)}
```
with absolute C. The formula chooses the intersection, the projected
subspace in G/V, and the graph of a linear lift to V/(V∩W).
The estimate follows from the uniform Gaussian-binomial factor bounds
(each is between (3^{b(a-b)}) and a constant times that monomial,
using (prod_{i≥1}(1-3^{-i})>0)). The j=0 terms contribute
no covariance. For j≥1,
```text
 d·3^j/j ≤ 3^d = k
```
since (3^j/j) is increasing. Hence
```text
 Var(X_t)/E[X_t]^2
 ≤ Csum_{j=1}^d 3^{-j(h-2d+j)+d(3^j-1)}
 ≤ C',3^{-h/2}.
```
It follows from Chebyshev that the expected number of bad shifts
t with X_t=0 is (O(sqrt{n0})); also (E|S|=n0/k).
A choice of S thus simultaneously has |S|≤3n0/k and
(O(sqrt{n0})) bad shifts by Markov.

For every good difference t choose V and partition the row labels
into its cosets, matching within each coset a to a+t. Nontrivial cross
differences lie in S; the literal two ordered cross products are
shared as before. Bad shifts use direct dot products. The exact
price is at most
```text
 n0²(1+1/k)+2n0|S|+O(n0^{3/2})
 =n0²+O(n0²/log n0).
```
Use any power n0=3^h comparable to sqrt(n) and block/pad only the
outer dimensions to obtain (n²+O(n²/log n)) over arbitrary
associative unital rings. This note does not improve the order of the
square-label masked overhead: allowing all V inside the mask theorem
would usually enlarge the correction offset set and make the above
compaction invalid there.
