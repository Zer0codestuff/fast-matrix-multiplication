# An explicit stretched-exponential overhead for the affine-incidence mask

This is a separate strengthening of the square-label masked leading-one
result. For each fixed prime \(p\) and square label order \(q=p^{2m}\),
the same width-two affine-incidence operator has a deterministic
ordinary exact signed-ternary circuit, over every associative unital
data ring, using
\[
  q^3\bigl(1+2^{-(\log q)^{1/2-o(1)}}\bigr)
\]
ordered data products. The \(o(1)\) is in the exponent; this notation
includes an absolute multiplicative constant in the relative overhead.
The pairing and correction tape are unchanged. Only the choice of a
small bank and the size of the direction subspace improve. The proof
uses the classical Weil bound for Kloosterman sums and Behrend's
progression-free construction, not a new estimate on either object.
No full-square exponent or runtime claim is made.

## 1. Prescribing independent linear constraints on a norm circle

Write \(r=p^m\) and \(\bar x=x^r\) on \(\mathbb F_q\). The norm-one
circle \(C=\{s:N(s)=1\}\) has \(r+1\) elements. For a nontrivial
additive character of \(\mathbb F_q\), write it as
\(s\mapsto\psi(\mathrm{Tr}_{q/r}(\xi s))\) for a fixed nontrivial
\(\psi\) on \(\mathbb F_r\), \(\xi\ne0\). For \(a=N(\xi)\), the
sum on C is the sum of \(\psi(\mathrm{Tr}(z))\) over \(N(z)=a\).
It is the negative of the Kloosterman sum
\(\sum_{x\in\mathbb F_r^*}\psi(x+a/x)\). Indeed for every trace
\(t\), the roots of \(X^2-tX+a\) are either (i) two distinct
\(\mathbb F_r\) roots contributing two to the split count and zero
to the norm-trace count, (ii) an irreducible pair contributing zero
and two, or (iii) a repeated root contributing one to each. In
case (i), one of the roots viewed in \(\mathbb F_q\) has norm its
square and trace twice itself, so cannot qualify as a trace-norm
root of the distinct-root polynomial. The multiplicities sum to
two in every case and \(\sum_t\psi(t)=0\), including in characteristic
two. Weil's bound therefore bounds every nontrivial coefficient
by \(2\sqrt r\) (see the finite-field formulation in the exact
formalization [KloostermanWeilBound](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/NumberTheory/KloostermanSalieAndCarlitzUchiyama/KloostermanWeilBound.html)).

Consequently any consistent system of K independent affine
\(\mathbb F_p\)-linear constraints on \(z\in\mathbb F_q\) contains
at least \((r+1)/p^K-2\sqrt r\) norm-one points, by additive
character orthogonality on the quotient. In particular every
right-hand side is feasible if \(p^K\le\sqrt r/3\).
For \(f(s)=-\bar s\), z=f(s) ranges over exactly the same circle.

## 2. Sparse types meeting a large punctured direction at every t

Pick a positive integer d, put \(k=p^d\), and set \(u=4d\).
Choose a 3-progression-free set \(A=\{a_1,\ldots,a_d\}\subset[0,M]\)
of distinct integers, where by Behrend one may take
\(M=d\exp(O(\sqrt{\log d}))\). One may find A by the standard
fixed-radius sphere embedded in no-carry digits; its setup
cardinality is polynomial in M, independent of data. Primary source:
[Behrend, 1946](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/).
Fix a field generator \(\theta\) of \(\mathbb F_r/\mathbb F_p\),
put \(c_j=\theta^{a_j}\), and take \(V=\operatorname{span}_{\mathbb F_p}
\{c_j\}_{j=1}^d\). The c_j are independent whenever M<m.

For each sign/value \(\eta\in\mathbb F_p^*\), each coordinate
\(b\in\{1,\ldots,u\}\), choose disjoint exponent intervals of length
\(2M+1\), one interval per (\(\eta,b\)); let \(E_{\eta,b}\) be the
initial exponent of the interval. Define the d(p−1) blocks of
u trace-label coordinates
\[
 P_{i,\eta,b}(x)=\mathrm{Tr}_{q/p}(\theta^{E_{\eta,b}+a_i}x).
\]
Let S be the set of types x for which, for some (i,η), all u
coordinates of that block are zero. Every such block has u independent
linear forms, because its exponents are distinct and below m;
nondegeneracy of the field trace pairing gives this even if
\(\mathrm{Tr}_{q/p}(1)=0\). Thus
\[
  |S|/q\le (p-1)d/p^u.
\]

For each target type t, require on a norm-one z
\[
 P_{i,\eta,b}(z c_j)=
   \begin{cases}
     -P_{i,\eta,b}(t)/\eta & i=j,\\
     0 & i\ne j.
   \end{cases}
\]
The exponents in these linear functionals are
\(E_{\eta,b}+a_i+a_j\). Within a role interval every occupied
diagonal exponent \(2a_i\) is distinct, and cannot coincide with
any offdiagonal sum: that is exactly the no-3-AP property.
All repeated offdiagonal sums request the same zero right-hand
side. Across roles the intervals are disjoint. Therefore the
system is consistent and uses at most
\(K=(p-1)u(2M+1)\) independent constraints, with exponents all
below m if K≤m/2−2. When also \(p^K\le\sqrt r/3\), §1 produces
a solution z for every t (search the circle, no numerical Fourier
oracle needed). Let s be its unique preimage under f.

For any nonzero \(\lambda=\sum_j\lambda_j c_j\in V\), choose i
with η=λ_i≠0. The whole (i,η) block of t+z λ is zero by the
prescribed identities. Therefore
\(t+f(s)(V\setminus\{0\})\subset S\) for every t. This argument
does not partition the random circle into disjoint candidate sets;
it is an explicit algebraic prescription, with both the field basis
and all exponent right-hand sides specified. Choosing d as large
as \(m^{1/2}\exp(-K_0\sqrt{\log m})\) for a sufficiently large
constant K_0 (depending at most on p) satisfies the budget on K,
and gives \(d=m^{1/2-o(1)}\).

## 3. Exact products and width

Use the quotient matching of MULTI-DIAGONAL-INCIDENCE-THEOREM.md
or the no-label-division lift in MULTI-DIAGONAL-ALL-LABEL-DEGREES.md
§3 with V as above. The latter uses cross offsets
\(D=\{-(\lambda'-\lambda)\lambda'\}\) of size at most k²,
since \(s f(s)=-1\) for all selected directions. Thus the pool
contains at most \(q^2|S|k^2\) physical cross pairs. Pairing every
one of the q³ target incidences by type, coset and intercept
supplies a private count \(q^3(1+1/k)\) and two ordered products
per correction coordinate. Since \(p^u=k^4\), the relative bank
charge is \(O_p(d/k^2)=o(1/k)\), giving the stated rate.

Separately, compose with the independently audited C892
signed multilane matching tape if desired: take d even, write
k=m0², and use at most k+(w−1)m0 private products per group and
w² per bank coordinate. Then the relative excess is
\(O(w/\sqrt{k}+w^2 d/k^2)\). All
\(w\le k^{1/2-\epsilon}\) for fixed \(\epsilon>0\) tend uniformly
to leading 1 on this same affine mask. This is subpolynomial
width, distinct from C's polynomial-width **dense** theorem.
