# Matching spectral limit in the uniform-moment, nonnegative alphabet class

Consider the Boolean alphabet mechanism behind the simplex private tape.
Choose \(w\) nonnegative functions \(g_\ell:\{0,1\}^m\to\mathbb R\) of
pairwise disjoint supports, all with the same positive mean \(\mu\), and
with all nonconstant Fourier coefficients of weights at most \(s-1\)
zero. Use \(D_\ell=\chi_{\bf1}g_\ell\) on the diagonal. Then all lanes
have the common top character coefficient \(\mu\); the remaining degrees
are at most \(t=m-s\). Even allowing arbitrary nonnegative real weights
and nonlinear disjoint supports, this approach must obey
\[
  \frac{s}{m}\le \frac{w}{2(w-1)},\qquad
  \frac{t}{m}\ge\frac{w-2}{2(w-1)} .
\]
This exactly matches the simplex recipe when \(w=2^h\). It does not bound
general projected tapes, signed \(g_\ell\), nonuniform common low moments,
or data arithmetic in characteristic zero outside this Boolean alphabet.

To prove it, take the member with least support density \(\rho\le1/w\).
Normalized inner products and Fourier characters for the Boolean cube are
used throughout. Let \(A\) be the adjacency operator of the \(m\)-cube
(bit flips). The eigenvalue on character weight \(a\) is \(m-2a\).
Nonnegativity gives \(\langle g,Ag\rangle\ge0\), while the moment
hypothesis gives
\[
 \langle g,Ag\rangle\le
      m\mu^2+(m-2s)(\|g\|_2^2-\mu^2).
\]
If \(s\le m/2\) the desired bound is automatic. Otherwise
Cauchy–Schwarz gives \(\|g\|_2^2\ge\mu^2/\rho\); insert this into the
previous upper bound (the coefficient \(m-2s\) is negative). Therefore
\(0\le 2s\mu^2+(m-2s)\mu^2/\rho\), equivalently
\(s/m\le1/[2(1-\rho)]\le w/[2(w-1)]\).
Equality also forces constant positive weight on each occupied class and
that each class have density \(1/w\) (apply the same inequality to every
class). If the width is not a power of two, that exact equality is
impossible for a finite cube. Equality does not constrain a limiting
exponent for other signed alphabets.

**Prior comparator.** The unweighted orthogonal-array analogue is the
classical strength/size bound, not a new coding-theoretic result. See
Bierbrauer, Gopalakrishnan and Stinson,
[Orthogonal Arrays, Resilient Functions, Error-Correcting Codes, and Linear
Programming Bounds](https://doi.org/10.1137/S0895480194270950). The short
weighted argument above is included only to scope the comparison for the
private-tape recipe, not as novelty in orthogonal arrays.
