# How many private summands must have denominators?

Internal. The model is the exact projected matching tape, with all
different-position products outside the tensor being measured here.
This is a count (and entropy) of **projected summands**, not a
large bit-cost lower bound for arbitrary matrix multiplication.

## 1. Drop nonintegral directions in a saturated quotient

Let a rational or \(p\)-adic tape for \(k\) independent width-\(w\)
diagonal slices, \(w\ge3\), have \(r=k+d\) gates. The projected
summand of gate j consists of the output vector \(W_j\) times,
for each position i, the rank-one-or-zero equal-position block
\(R_{ij}=a_{ij}b_{ij}^{\mathsf T}\). Say a summand is p-integral
if all its coefficients in **these projected blocks** are p-integral.
If \(g_{p,0}\) summands are not, then
\[
  g_{p,0}\ \ge\ k+d-\binom{d+p-1}{p}.
\]
In particular \(g_{2,0}\ge k-\binom d2\).
This applies even when all other (different-position) terms of an
individual gate have denominators.

Proof. Drop all \(g_{p,0}\) bad gates by quotienting the output
vector space over \(\mathbb Q_p\) by the span of their output
vectors, using its intersection with \(\mathbb Z_p^k\) as the
saturated lattice. Its rank \(\ell\) is at most \(g_{p,0}\);
the quotient is a free lattice of rank \(k-\ell\). Among the
images of the original standard coordinate directions choose
\(k-\ell\) which are a basis over \(\mathbb Z_p\): select a basis
mod p of the free quotient and use Nakayama/invertibility of the
square determinant. Retain only the corresponding physical
input positions on both arms. Their independent width-w diagonal
targets are unchanged in these basis output coordinates.

A p-integral projected summand can be written with integral data
in this same model: normalize its output vector to be primitive by
moving a common power of p into each local block. Each new block
is rank at most one with integral entries (a unit entry in the
primitive output vector witnesses integrality). An integral rank-one
matrix over a DVR factors into two integral vectors: take a
column with minimal-content valuation, divide it to a primitive
column, and read off every other coefficient using its unit row.
Each position can be factored separately since crossed coefficients
are not fixed. Concatenate these local factors to obtain a whole-gate
presentation. Thus quotienting and reducing the good gates modulo p
gives an exact projected tape with \(r-g_{p,0}\) gates and
excess \(d'=d+\ell-g_{p,0}\le d\). If the quotient is trivial
the stated bound is immediate from \(\ell=k\); otherwise apply the
existing characteristic-p Frobenius lower bound to obtain
\[
 r-g_{p,0}\ \le\ \binom{d'+p-1}{p}
                   \ \le\ \binom{d+p-1}{p}.
\]
Reducing may delete further zero gates; alternatively include
those redundant gates in the post-reduction count. If too many
zero gates invalidate a formulation of the feature bound for
redundancies, the same inequality follows as follows: let the
nonzero count be \(r'\le r-g_{p,0}\), with excess \(d''=r'-(k-\ell)\).
The Frobenius lower gives
\(k-\ell\le f(d'')\), where \(f(x)=\binom{x+p-1}{p}-x\) is
nondecreasing in the nontrivial range \(x\ge w-1\).
Then \(k-\ell\le f(d')\) and restoring the redundant product
count gives the displayed inequality. The new quotient bases need
not be coordinate projections of the original output, but the
retained input position targets are precisely the new coordinate
basis. This use of output directions does not assume that
nonintegral terms touch different positions.

More generally, remove only the \(g_{p,H}\) summands with projected
depth strictly larger than H, i.e. those not integral after
multiplication by \(p^H\). The same proof leaves a tape of
normalized depth at most H (the local rank-one factors of
\(p^H R\) can be taken integral). Apply the separately proved
C980 depth bound to the good tape. If its bound is
\(r'\le\binom{d''+T(p,H)}{T(p,H)}\), monotonicity of the analogous
\(f\) gives
\[
  g_{p,H}\ge r-\binom{d+T(p,H)}{T(p,H)}.
\]
Here \(T(2,H),T(3,H)=3[(H+1)p^{3H+1}-1]\) and its stated larger
bound for other fixed primes. Use Frobenius for the sharper H=0.
This transfer sketches a quantile corollary; it does not
replace the independent justification of C980's depth lemma.

## 2. Denominator entropy for a rational polylog-overhead conjecture

Normalize each nonzero pair of rational input forms to primitive
integer coefficient vectors by absorbing scalars in the output
vector. Take the gcd of their combined **equal-position** block
entries and divide all such blocks by that integer (then refactor
locally if expressing the whole gate). Its product with the output
column yields a rational output vector of least-common denominator
\(D_j\). As the remaining block entries have collective gcd one,
\(v_p(D_j)>H\) if and only if this projected summand has depth
greater than H. Therefore its canonical denominator entropy is
\[
 \sum_j\log D_j=\sum_p\log p\sum_{H\ge0}g_{p,H}.
\]

Suppose \(d=O((\log k)^C)\) with fixed C. Uniformly for primes
\(p\le c_C\log k/\log\log k\), an elementary binomial bound
gives
\(\binom{d+p-1}{p}\le(d+p)^p\le k^{1/2}\)
for a sufficiently small fixed \(c_C>0\). Thus at every
such prime at least \(k-k^{1/2}\) projected summands have
positive denominator valuation. The prime Chebyshev bound
\(\sum_{p\le x}\log p=\Omega(x)\) gives the necessary bound
\[
       \sum_j \log D_j=\Omega_C\!\left(
                  \frac{k\log k}{\log\log k}\right).
\]
In particular hypothetical rational polylog-excess tapes
cannot use only one fixed prime or any fixed finite list of
denominator primes; and not just a small exceptional number
of gates can account for the difference between the exact
finite-field and rational cases. For the existing width-three
cube-root-overhead rational family, the immediate 2-adic
consequence is \(k-O(k^{2/3})\) nonintegral projected summands,
consistent with its half-integer decoder. This does not lower
bound bit complexity under arbitrary inter-gate computation
or other global tensor formats.
