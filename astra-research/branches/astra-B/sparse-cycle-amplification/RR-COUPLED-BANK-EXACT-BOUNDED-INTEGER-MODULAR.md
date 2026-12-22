# Exact bounded-integer incidence outputs from a growing CRT modulus

**Claim (modular word multiplication only; audit requested).** Fix \(C>0\).
For \(Q=2^m\) respectively \(Q=3^m\), let
\(w\le Q^{1/300}\) respectively \(w\le Q^{1/750}\), and suppose
all integer input coordinates are of absolute value at most \(Q^C\).
The \(Q^3\) specified affine-incidence dot products can be recovered
exactly using a single circuit over \(\mathbb Z/M\), with
\(M=Q^{O_C(1)}\), that uses
\[
  Q^3+O_C\!\left(Q^3
        \exp\!\left(-c\,{\log Q\over\log\log Q}\right)\right)
\]
modular ordered products, some \(c>0\). Coefficients and residues
fit in \(O_C(\log Q)\)-bit words (a constant number of model words).
No total operation/time bound is asserted, and this is **not**
a bilinear rank bound in characteristic zero or a circuit on
unbounded integers with no modular reductions. The prior signed
arbitrary-ring circuits remain separate.

The physical grouping, conditional type/offset bank and binary
polar intercept are exactly those of
RR-COUPLED-BANK-POSITIVE-DATA-TRACE.md. The new point is a helper
saving uniform for all data primes up to \(O_C(\log Q)\), rather
than an invocation of a theorem with unspecified constants as
the data characteristic grows.

## 1. Uniform trace shadow for all sufficiently large data primes

Use r for the prime **data** characteristic in this proof; it
can grow with Q. Fix a prime block count R, larger than needed
for the chosen \(\beta<1-1/R\), and restrict \(r\ge r_0>2R\).
Set \(\ell=Ra\) with \(r\nmid a\), \(q=r^\ell\), and
\(s=r^a-1\). Distinct Frobenius orbits among multiples of s
modulo \(q-1\) give at least \((q-1)/(s\ell)\) lanes. Orbit size
divides \(\ell\) and for the selected same-lane multiplicity
\(\ell^2/o\) the denominator is a unit modulo r. Thus the
prime-field trace tape (C903 with no prime-power lift needed)
inherits its exact matched-coordinate identities and distinct
orbit counts, even when r varies.

For every nonzero multiple z of s with \(1\le z\le q-2\),
its digitwise complementary exponent e=q−1−z is another
nonzero multiple. Sum the R length-a limbs of e. Their sum
is \(j(r^a-1)\) with \(1\le j<R\), so columns with indices
1 through a−1 have output digit r−1 (because \(j<r\)).
The incoming carry into any column is at most R−1.
Consequently the sum of input digits in each such column
is at least \(r-R\). If a digit vector v belongs to the
digitwise downset of z, the sum of its R **deficits** from
r−1 in each of those columns is therefore at least \(r-R\):
those deficits dominate the corresponding digits of e.
There are \({r-1\choose R}\) tuples of R nonnegative deficits
of sum at most \(r-R-1\) (no coordinate upper cap binds).
For \(r\ge2R\) their fraction among all degree-r digit tuples
is at least \(2^{-R}/R!\). Different columns consist of
disjoint independent digits. Therefore the union D of the
downsets for **all** nonzero multiples (and 0) satisfies
\[
    |D|\le q(1-2^{-R}/R!)^{a-1}
             \le O_R(q\,\exp(-c_R\ell)),\qquad
    c_R>0 ,
\]
uniformly as both r and \(\ell\) grow. This estimate covers
independently Frobenius-doubled/negated exponents and all
translate expansions in the trace proof; no additional factor
involving the number of lane pairs is needed.

## 2. Field-size choice and number of partial matching classes

Let \(k=p^d\), p the fixed affine label prime 2 or 3, with
\(k=Q^{\gamma+o(1)}\) in the wider trace-bank construction.
Write \(\ell_0=\log_r k\). For all our data primes
\(r_0\le r\le O_C(\log Q)\), thus
\(\ell_0=\Omega_C(\log Q/\log\log Q)\).
Choose the least allowed degree with \(q=r^\ell\ge2k\).
The step between allowed degrees is at most 2R (r does
not divide R, and consecutive a cannot both be divisible
by r), so
\[
  2k\le q\le 2k r^{2R}=k\,\operatorname{polylog} Q .
\]
Then \(\ell=\ell_0+O_R(1)\), and \(D/k\le
\operatorname{polylog}Q\exp(-c_R\ell_0)
=\exp(-\Omega_C(\ell_0))\) uniformly as Q increases.
Moreover \(\log q/\log k=1+o(1)\) uniformly, so the strict
weighted-bank exponent slack \(qk\)-scale inequalities of the
fixed-characteristic setting remain true. The lane count
\((q-1)/(s\ell)\) is enough uniformly for \(w\le q^\beta\)
with fixed \(\beta<1-1/R\).

The number of injective label classes need not be constant.
The same deterministic collision bound gives \(n_{j+1}\le n_j^2/q\)
on leftovers. From \(q\ge2k\) and \(n_0=k\) one gets
\(n_j\le k\,2^{-(2^j-1)}\); choose \(j=O(\log\log Q)\)
so \(n_j<1\). Each class uses at most two helper sets of size
D as before, so the extra private products per original matching
are \(O(D\log\log Q)\), still bounded by
\(k\exp(-\Omega_C(\log Q/\log\log Q))\).
Give the bank an extra class-index factor of at most the same
size; polylog factors are absorbed by its fixed strict
power-saving bound in Q. The polar- and relative-label
multiplicities did not depend on r.

## 3. Exact recovery over the integers and cost interpretation

Let \(M\) be the product of primes \(r_0<r\le
(2C+\alpha+3)\log Q\), with \(\alpha\) the chosen width exponent.
The prime number theorem gives
\(\log M=(1+o(1))(2C+\alpha+3)\log Q\), so for large Q
\(M>2wQ^{2C}\), and it has polynomial size in Q.
For each such prime the circuit computes the same desired
ordered masked products over F_r. Zero-pad the component
gate sequences to the **maximum** number of product gates,
and combine the input/output coefficient arrays positionwise
by CRT. This yields one circuit over \(\mathbb Z/M\) of
the claimed maximum size, not the sum of sizes over primes.
All matrices, widths, labels and output projections are fixed
before combining each coefficient; component-specific partitions
and charts are allowed after padding because only the final
polynomial identity is being glued.

Each true integer output lies in
\([-wQ^{2C},wQ^{2C}]\), so reducing the input and finally taking
the unique signed representative in \((-M/2,M/2)\) recovers it
exactly. All additions, scalar scales, and modular reductions
still need to be accounted for if using total bit cost. The
word-products scope charges a multiplication in \(\mathbb Z/M\)
as one modular product on a constant number of logarithmic-size
words; the result does not say that all remaining operations
are near-linear in the number of outputs.
