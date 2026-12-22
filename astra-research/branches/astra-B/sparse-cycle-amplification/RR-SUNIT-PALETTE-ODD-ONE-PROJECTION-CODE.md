# Odd-label simplification: one projected channel and literal symbol-one distance

This is a proof simplification of the separate fixed-odd-prime strict-linear
S-unit theorem, not a numerically optimized width. Combine the two-independent-arm
projection lemma in RR-SUNIT-PALETTE-TWO-PROJECTION-SEPARATION.md with the
tower and output-linear identical tiles already stated in the binary and
odd notes. Here is why **one** channel per role suffices in odd characteristic,
without taking \((p-1)\) channels or requiring cancellation simultaneously
for every nonzero symbol at that role.

Let \(p\) be a fixed odd label prime. Choose independently one
\(\pi_A,\pi_X:\kappa(P)\to\mathbb F_p\) at each role, and accept a
unit on target bit \(t_i\in\mathbb F_p\) when the left and reciprocal
right values respectively project to \(-t_i\). For any s the two
nonzero residue vectors are assessed by independent functionals, giving
probability exactly \(p^{-2n}\) across n roles; dependence at a
single role between s and \(s^{-1}\) is irrelevant. Distinct unit
pairs can cause dependence within an arm only when
\(s'(P)=\lambda s(P)\) for some nonzero \(\lambda\in\mathbb F_p\),
at at most N/2 fresh roles per \(\lambda\), since the common pole
divisor is \(D_0\) and their principal divisors are distinct.
The two-projection second moment with \(J=1\) thus realizes
exponentially almost all type entropy when the fixed role/supply
ratio is chosen sufficiently large. Apply full alphabet Sauer
now with alphabet just \(\mathbb F_p\): at a positive linear
number \(n'\) of retained roles all p-ary sequences are realized.
The fixed-function reciprocals and literal A, X, C tiling are unchanged.

Use a uniformly random linear code of even dimension \(d\) at
most \(n'/(64p\ln p)\), up to a rounding error of at most two
from below. For every fixed nonzero message, the output codeword
coordinates are independent uniform \(\mathbb F_p\) symbols,
so the number of literal \(+1\) symbols is
\(\operatorname{Bin}(n',1/p)\). A Chernoff bound gives
\[
  \Pr[\#\{i:c_i=1\}<n'/(2p)]
     \le \exp(-n'/(8p)).
\]
Union bound over at most \(p^d\) messages is \(<1\) for large
\(n'\); in particular the successful generator is injective.
This can be selected by finite search. Both a nonzero message
and its negative are separately included, as required for
ordered crossings. This is a fixed-symbol distance property,
not merely Hamming distance.

Lift the code through Riemann–Roch with scalar role values.
The paired shifts preserve \(\pi_X(x)-\pi_A(a)\). At a role
where \(\delta_i=1\),
\[
   \sigma_i=t_i+\pi_X(r_t\delta_i)=t_i-t_i=0.
\]
We do not claim a forced zero at any other symbol. The source type
still remains independent of the literal offset
\(e=\delta^2/2\), because \(s_t r_t=1\) holds in the function
field, and the polar correction uses division by 2 only in
the **label field**. The C892 signed private tape is over arbitrary
associative data, \(k=p^d\), \(w\le p^{d/4}\).
Each fixed nonzero \(\delta\) contributes at most the fraction
\(p^{-n'/(2p)+O(1)}\) of residual types, so even the redundant
bank charge \(w^2 k^2 p^{-n'/(2p)+O(1)}\) decays exponentially
in \(n'\). Shared ratio \(w/\sqrt k\le p^{-d/4}\)
also decays. All estimates have fixed positive gaps for each p.

Take a fixed sufficiently high-base refined tower (degree-b supply ratio
arbitrarily large) and \(g\) between fixed multiples of m.
A sufficiently large fixed \(F_p\) makes the local thin cutoff
loss less than half the decoder saving, exactly as in the
original odd addendum. Thus all label degrees and arbitrary
associative data rings attain strict \(O(Q^3)\) scalar arithmetic
and \(Q^3(1+O(Q^{-\eta_p}))\) paired products at
\(w\le Q^{\alpha_p}\) for fixed positive constants depending on p.
This simpler proof does not depend on the older same-projection
odd degeneracy estimate, and has no implication about p growing
with m. No publication.
