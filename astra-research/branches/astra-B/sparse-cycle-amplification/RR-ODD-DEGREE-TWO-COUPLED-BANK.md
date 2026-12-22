# Degree-two descended places improve the signed odd-label rates

**Analytic strengthening (audit requested).** Fix any odd prime p.
For all sufficient large \(Q=p^m\) (all m) the ordinary
affine-incidence masked product \(y=ax+b\) of width
\(1\le w\le Q^\alpha\) has an exact signed-ternary circuit over
every associative unital data ring using \(Q^3+O_{\alpha,p}(Q^{3-\eta})\)
products for some \(\eta>0\), for each fixed
\[
           0<\alpha< {1\over 10(8p+5)(p+1/10)}.
\]
In p=3 one may, for example, fix \(\alpha=1/1000\) (the bound
above is about .0011123). Unlike the refined degree-six-place
route, this uses the original degree-p tower steps and *all*
nonzero-trace starting values, not just starting values already
of degree two. It is not a data-characteristic restriction, a
claim that p may grow with Q, or a dense multiplication result.

## Places and fibre budget

Descend the second García–Stichtenoth tower with \(r_0=p\)
from Fp² to Fp as in C910 §5. Its steps have degree p, constants
are Fp, the designated pole is rational, and the genus is
\(g_j=(p^{\lfloor j/2\rfloor}-1)(p^{\lceil j/2\rceil}-1)
\le p^j-1\).
Over Fp² all \(p(p-1)\) x1-values with nonzero trace to Fp split
completely at each step. The right side in the tower equation
is norm divided by trace, nonzero in Fp, and each trace
fibre has p distinct roots again of nonzero trace. Of those
\(p(p-1)p^{j-1}\) places at level j, **exactly p−1** remain
Fp-rational: there are p−1 nonzero-trace initial values in Fp
and each has just one next Fp value, since in Fp the trace
equation is \(2x=\mathrm{rhs}\). All others have some tower
coordinate outside Fp and therefore belong to orbits of size
exactly two. This yields at least
\[
  \frac{(p-1)(p^j-1)}2\ \ge\ \frac{(p-1)g}2
\]
degree-two places over Fp. It is important not to discard the
nontrivial lifts of rational starting values as they themselves
give places of degree two.

For each m choose the largest level \(g\le m/(8p+5)\). Its
next genus is at most \((p+1/10)g\) for large m, by the
explicit genus ratio, hence
\(g>m/[(8p+5)(p+1/10)]\). Choose \(n=\lfloor g/2\rfloor\)
groups of p−1 distinct degree-two places, one for each role
\(\eta\in F_p^\times\). The total degree \(G_0=2(p-1)n\)
is allowable by the count. Pick a degree-m E by the same
Hasse–Weil argument and define
\(B=(G_0+2g-1)P_\infty,\ A=(m-1)P_\infty-B\).
The E evaluation injects \(L(A+B)\); at the role places both
A and B evaluate surjectively by Riemann–Roch subtraction.
Use the C910 inverse-fibre type constraints
\(\pi_{i,\eta}(s)=\pi_{i,\eta}(s^{-1})=-t_{i,\eta}/\eta\)
on the evaluated \(L(A)\). Their codimension is
\(2G_0+3g-1\le(2p+1)g-1<(m/4)-\Omega(g)\), so the inverse
graph Kloosterman estimate gives a valid s for every type.
Use a single section replicating p-ary code values into their
role places; limited RR multiplicativity is unchanged.

## Coupled price

Take d the largest even integer ≤\(.4 n\) and choose a p-ary
generator g by conditional expectation over unrestricted
random parity columns, for the enumerator
\[
  \Psi = \sum_{z\ne0}p^{-2\mathrm{wt}(g(z))}.
\]
It has expected upper bound
\((p^d-1)((1+(p-1)/p^2)/p)^n\), since for each nonzero fixed z
every independent random column is uniform in Fp. A map
achieving at most this expectation is injective (any nonzero
kernel word contributes 1, but the bound is <1).
Lift its words to V and put \(k=p^d\), so the signed tape has
k+(w−1)√k private products per matched packet.

For a fixed nonzero \(\lambda\in V\) every possible crossing
type has a prescribed zero at its nonzero-symbol role, giving
quotient fraction \(p^{-2\mathrm{wt}(g(z))}\). The symmetric
odd-label offset \(\lambda^2/2\) is **one** label-only value
for that \(\lambda\). Thus the summed bank price relative to
\(Q^3\) is at most \(w^2\Psi\), not k times that.
For \(w\le\sqrt{k}\) it is at most
\[
    p^{2d}\left({1+(p-1)/p^2\over p}\right)^n .
\]
This is a fixed negative power: \(-\log_p((1+(p-1)/p^2)/p)\)
is increasing on p≥3 (the log numerator of the subtracted
ratio decreases while its denominator increases) and at p=3
equals \(\log_3(27/11)>.8\); \(2d\le.8n\).
The private overhang likewise vanishes at fixed power since
\(d/2\ge .2n-O(1)>.1m/[(8p+5)(p+1/10)]-O(1)\).
Partners are grouped by the exact projected quotient, so
the physical bank prices \(Q^3/|M|\) pairs per type/offset
and all incidence outputs appear once. No part of this rate
comes from changing the physical mask or from asymptotic
padding between label orders.
