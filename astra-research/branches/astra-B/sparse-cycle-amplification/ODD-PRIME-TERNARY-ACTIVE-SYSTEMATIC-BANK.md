# Three active addresses per systematic bit improve the dense width threshold

**Theorem.** For every fixed positive data characteristic M and
every
\[
  0<\alpha<\alpha_*=
    {\log_2(4/3)\over 1+\log_2(5/3)+\log_2(4/3)\log_2 3}
    =0.17330891569\ldots ,
\]
all sufficiently large outer sizes N and every \(1\le w\le N^\alpha\)
admit an explicit exact ordinary bilinear circuit for
\((N\times w)(w\times N)\) using \(N^2+O_{\alpha,M}(N^{2-\eta})\)
ordered data products, some \(\eta>0\). Valid over associative unital
rings of the indicated characteristic, with coefficients in their
prime subring. The already stronger bound .20751875… in characteristic
a power of 2 remains unchanged. This is a product-count claim, not
a bound on additions, runtime, characteristic zero, or square MM.

For reference, [Lee v2 Theorem 1.1](https://arxiv.org/html/2612.07975v2)
achieves \(\Theta_\alpha(N^2)\) for \(\alpha<2/(5\log_2 5)
=0.1722706232\ldots\) across **all fields**. The wider range here has
leading coefficient 1 but holds in the narrower fixed positive-
characteristic setting. The formulas use a different geometry and
do not assert priority against all of the literature.

**Prior-art correction.** [Uznański, 16 December 2026](https://github.com/izulin/thinmatmul), Theorem 1.1, already states a stronger dense result for every fixed thin-width exponent below 1/2, with both a leading-one product count and quadratic total operations over arbitrary rings. This local dense construction is an alternative, not a global improvement. Lee is only a comparison to that specific older theorem.

## 1. Active non-group coordinates

Let S be any fixed three-element subset of \(F_2^2\), and set
\[
    G=(F_2^2)^\ell\times F_2^L,\qquad
    X=S^\ell\times F_2^L,\qquad N_0=|X|=3^\ell 2^L .
\]
Rows and columns are indexed by X, not all of G; no factor 4/3
per coordinate is introduced in the physical matrix dimensions.
Use a mixed-coordinate systematic generator \(g(z)=(z,h(z))\)
for \(z\in F_2^\ell\), where h has L binary columns. The product
\(t\&g(z)\) denotes multiplication by one bit in each of the
\(\ell+L\) coordinate blocks. On systematic block j it is
\(t_j z_j\in F_2^2\); random parity blocks have one bit.

For each desired difference \(t\in G\), the actual possible row
set is \(X_t=\{x\in X:x+t\in X\}\), a product of local intersections
in the systematic blocks and full binary factors. At a systematic
block the set \(S\cap(S+t_j)\) is preserved by adding \(t_j\):
if both a and a+t_j are in S, the same statement holds after
swapping the two. For t_j=0 this is trivial, and for t_j nonzero
the intersection has size exactly 2 (though only stability is
needed). This is not a claim that S itself is a subgroup or that
S is preserved under every shift. Consequently \(X_t\) is
preserved by **every** element of \(H_t=\{t\&g(z):z\in F_2^\ell\}\).
If the map is injective (good t), X_t is a union of whole H_t
cosets of size \(k=2^\ell\), with no partial cosets to pad or
throw away. On one such coset use all rows \(a_0+t\&g(b)\) and
matched columns \(a_0+t\&g(b)+t\) for the \(k\) binary labels b.
Literal output pairs globally partition by t and coset. Bad t
are billed classically only for the actual active pairs in X².

## 2. Crossing bank and bad difference cost on ordered active pairs

For two labels b,b' from a common private class, let \(z=b+b'\ne0\).
At its crossing the ordered active row and column x,y satisfy
\(x+y=t\&(1+g(z))\), hence every physical block indexed by the
support of \(g(z)\) is zero in x+y. In a systematic block with
\(z_j=1\), exactly 3 of its 9 ordered active pairs meet this
zero condition, a factor 1/3. In a binary parity block where
\(h(z)_j=1\), exactly 2 of 4 ordered active pairs meet it.
Thus the number of possible physical pairs for this z is bounded
by \(N_0^2 3^{-\mathrm{wt}(z)}2^{-\mathrm{wt}(h(z))}\).
This count is over pairs, not over uniformly distributed t in G;
the actual difference distribution is not uniform.

Use the same constant class partition into injective \(F_p\)-linear
label maps of ODD-PRIME-RELATIVE-LABEL-BANK.md. In class j one has
at most \(2^{\mathrm{wt}(z)}\) possible differences \(d_0\) in
the helper label field \(F_q\), and at most q values of the
relative evaluation u. The literal same two gate factors at
(x,u) and (y,u−d0) are used for that key. The only change is the
physical eligible-pair count, so the bank price is at most
\[
  O(q N_0^2)\sum_{z\ne0}(2/3)^{\mathrm{wt}(z)}
                             2^{-\mathrm{wt}(h(z))}.
\]
The O constant is the fixed number of classes. Each bad t has some
\(z\ne0\) with \(t\&g(z)=0\), so every actual active pair of that
difference has zero in those same support blocks. Union bounding
these pairs (even if a pair has more than one witness) gives at most
\(N_0^2\sum_{z\ne0}3^{-\mathrm{wt}(z)}2^{-\mathrm{wt}(h(z))}\).
Thus direct bad outputs cost at most the bank bound since \(w\le q\).
Neither ledger adds an overhead per point of the inactive ambient
space. Good-t private gates cover at most \(N_0^2\) diagonals and
multiply their count by \(1+O(D/k)\), just as before.

## 3. Weighted average and parameters

Choose the L parity columns of h by minimizing the conditional
expectation of the mixed enumerator. Before conditioning this is
\[
  \left((1+2/3)^\ell-1\right)(3/4)^L .
\]
All summands explicit functions of the remaining columns are
computed exactly using rational numbers. The systematic part
remains injective regardless of h.

Put \(c_0=\log_2(4/3)\) and \(B=\log_2 N_0=L+\ell\log_2 3\).
Choose \(\alpha<\tau<\gamma<\alpha_*\), then
\(\tau/\gamma<\beta<1\). Take the prime-power tape's shadow
saving \(\delta>0\) for fixed p,m,β, and only then choose \(\lambda>1\)
so close to 1 that both \(\lambda(1-\delta)<1\) and
\[
   \gamma\big(\lambda+\log_2(5/3)+c_0\log_2 3\big)<c_0 .
\]
For each growing L take
\(\ell=\lfloor\gamma L/(1-\gamma\log_2 3)\rfloor\), so
\(\ell/B=\gamma+O(1/B)\). The grid sizes \(3^\ell 2^L\)
are increasing with bounded successive ratio. Use allowed field
degrees as in the earlier note so \(q=k^\lambda\) within fixed
multiplicative factors. Then \(w\le N_0^\tau\) is within the tape
range for large grids and the two relative excesses are
\[
 O(k^{\lambda(1-\delta)-1})+
 O(N_0^{\gamma(\lambda+\log_2(5/3)+c_0\log_2 3)-c_0}).
\]
Both powers are negative. For arbitrary N use the largest such grid
side \(\le N^\kappa\) for fixed \(\alpha/\tau<\kappa<1\); bounded
successive ratios give \(N_0\ge cN^\kappa\). Tile and pad the two
outer dimensions alone. The bound
\((N+N_0)^2(1+O(N_0^{-\theta}))\) gives the claimed power saving.
CRT over fixed prime-power divisors of M is unchanged; pad the
component gate lists to their maximum, not sum.

The active triple is the minimum-cost integer alphabet in the
restricted variant with a single binary index bit and shift
\(c_jt_j\) per systematic coordinate. For any active alphabet of
size A stable in the above intersection sense, one crossing bit
forces equality (probability 1/A). Its normalized per-index
factor is \((1+2/A)A^{c_0}\). This continuous function is decreasing
up to \(A=2/c_0-2\approx2.82\) and increasing thereafter; integer
A=3 beats A=2 and A=4 (which tie), and is best. No general
optimality is claimed for coupled-coordinate selectors.

The one-bit optimality within this local architecture persists for
unequal active row and column alphabets A,B and arbitrary stabilized
shifts, not just shift t. For \(X_t=A\cap(B+t)\), let \(r_t\) stabilize
\(X_t\) and select \(v=t+r_t\). For any \(x\in X_t\), both
\(x+v=(x+r_t)+t\in B\) and \(x+r_t\in X_v\), so
\(X_t\subseteq X_v\) and \(X_t+t\subseteq X_v+v\). The selected
difference fibers therefore cover A on the row side and B on the
column side over all t. Their total pair mass is at least
\(\max(|A|,|B|)\ge\sqrt{|A||B|}\). If alternating rectangular
coordinates to balance the outer size at geometric mean m, no
smaller relative mass than 1/m is possible. Moreover for unequal
integer sizes with m<3, the only nontrivial pairs \((|A|,|B|)\)
have \(\min(|A|,|B|)\le2\), giving bank mass at least 1/2,
so they cannot improve the ternary optimum; for m≥3 the continuous
expression already increases. Singleton dimensions are also
dominated since their bank mass is at least 1. This is purely an
obstruction for independently charged one-bit blocks, not all
mixed or nonlinear selectors.

## Exact integrated replay

PYTHONDONTWRITEBYTECODE=1 python3 replay_odd_prime_ternary_active_bank.py
uses \(3^4\times2=162\) **active** physical indices inside a
512-address ambient group, p=3, F81 tape labels and a true collision
split 15+1. It rechecks each support-eligible pair count in §2,
exactly 648 complete good cosets, 10,368 good and 15,876 bad
outputs, and explicit equality of 2,080,080 relative bank uses
on 698,724 keys. All 26,244 outputs match direct ordered
multiplication on M₂(F₃). The fixture uses a two-lane exponent
list and intentional replay-friendly finite parameters; it
validates routing and bank accounting, not an arithmetic win
at this finite size. Separate analytical C review confirmed full
active fibers, nonuniform pair weights and the limiting exponent.
The independent prime-power fixture and the prime-ring proof
remain in the cross-characteristic tape note.
