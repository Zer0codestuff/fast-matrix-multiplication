# Asymmetric steering charts for every fixed odd label prime

**Separate parameter extension for independent audit.** Assuming the
chart compiler in [the binary/ternary theorem](RR-ASYMMETRIC-STEERING-ALL-DEGREE-COMPILER.md),
its exact output and all-ring arithmetic bounds also hold for
every fixed label prime \(p\ge5\), all sufficiently large \(m\),
\(Q=p^m\) and \(1\le w\le Q^{1/(20000p^2)}\).
The paired product count is \(Q^3+O_p(Q^{3-1/(7000p^2)})\).
The total scalar arithmetic is
\(O_p(Q^3(\log Q)^2(\log\log Q)^2)\). These constants may depend
on the label prime, not the data ring. This note does not improve the
binary/ternary constants or claim simultaneous uniformity as p grows.

Reuse [the all-odd-prime ordinary-divisor theorem](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md)
§3 for degree-\(2p\) roles, available asymptotic ratio \(>p^2\)
per genus; packed blocks are two-dimensional over \(\mathbb F_p\)
for each nonzero code symbol. This is the already-audited
\(r_0=p^p\) refined tower with ordinarity and jumps at most \(p+o(1)\).
Set
\[
  n=\lfloor m/(1000p^2)\rfloor,\quad
  G=2pn,\quad
  n/p^2\le g\le(p+.1)n/p^2,
\]
taking the first level whose genus reaches the left endpoint.
Use the same evaluation place degree m, the two divisors
\(A_s+B=C\) and the large-fibre codimension
\(c_s=2G+g+O_p(\log m)\) as before. Set the smaller fibre dimension
\(d_R=2c_s+n\) and \(\deg A_r=d_R+G+g-1\).
Subtract a nonnegative amount of \(P_\infty\) from \(A_s\)
to get \(A_r\); both \(A_r\) and \(A_r-\mathcal R\) have RR
dimensions given by their degrees, and \(A_r+B\le C\).
The same one-sided Parseval proof misses each type with probability
\(O_p(p^{-n})\), so a fixed product palette size e.g. \(3000p^2+1\)
hits all types. Its constant factor is absorbed. The common small
right-shift space \(X=L(A_r+B)(E)\) has
\(\dim X=d_R+2G+g-1=6G+3g+n+O_p(\log m)\).
With \(\theta=G/m,\xi=\dim X/m\), this gives
\[
 \theta+\xi\le
 \frac{14p+1+3(p+.1)/p^2}{1000p^2}+o(1)
 < \frac{.01433}{p}+o(1).
\]
Since p is fixed the o(1) terms do not consume the strict gap.
The bank thinness loss
\((\theta+\xi)^2/(1+\theta)\) is \(<.000206/p^2\) eventually.

For even \(d=.45n+O(1)\) use the existing \(p\)-ary
weighted inventory, \((p^d-1)((1+(p-1)/p^2)/p)^n\), now
times \(w^2\) for the lanes and a constant for the palette.
By the audited strict logarithmic bound \(>.9\), its saving is
\(\eta_B>(.9-.45)/(1000p^2)-2/(20000p^2)
=.00035/p^2\), strictly larger than the thinner-shape loss.
The shared saving \(d/(2m)-\alpha_w\) tends to
\(.000175/p^2>1/(7000p^2)\).
For A/B pregates the extra room is \(\xi-\alpha_w\) and
\(\theta-\alpha_w\) respectively; both exceed the loss since
\(\theta= .002/p+o(1)\), \(\xi\ge6\theta+o(1)\).
Standalone shared output batching has loss \((d/m)^2/3\),
smaller than its stated saving. All divisor degrees are comfortably
in their asymptotic regimes (\(c_s/m<.001\) at worst p5).
 
There is no new coordinate argument: the same centered chart,
symmetric \(h(v)=-v^2/2\) in the label field, and fixed
convolutions over \(\ker\pi\times K\) apply unchanged.
For each nonzero relative code symbol \(\eta\), the role block
where its crossing type vanishes is exactly the block indexed by
\(\eta\); its raw residue prescription is \(-t_\eta/\eta\).
C948 is uniform for each fixed p and needs no invertibility of p
in the data ring. The product calculations still occur in the
original data ring, not its central coefficient design extensions.
No publication.

