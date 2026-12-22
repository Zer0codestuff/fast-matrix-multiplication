# Ordinary RR divisors and overshoot pricing improve all-ring affine-mask widths

**Theorem (analytic; fresh audit requested).** Fix \(Q=2^m\) or
\(3^m\). For all sufficiently large m, the physical affine-incidence
product (only outputs \(y=ax+b\)) of width at most \(Q^{1/150}\)
respectively \(Q^{1/166}\) has an exact signed-ternary circuit over
every associative unital data ring using \(Q^3+O(Q^{3-\eta})\) ordered
products, for a fixed \(\eta>0\). No dense or total-arithmetic claim.
The two ingredients below are in addition to the already-audited
constant product palette, coupled bank, binary polar intercept,
and packed ternary roles of
RR-PRODUCT-PALETTE-AND-PACKED-ROLES.md.

## 1. Codimension \(2G+g+O(\log m)\) with ordinary divisors

Let \(\mathcal R\) be the sum of chosen distinct role places, of total
degree G. Use the same refined second García–Stichtenoth towers
with parameters \(r_0=4,27\), and rational pole \(P_\infty\)
outside the split role locus. The refinements have ordinary curves:
[Ballet–Pieltant, arXiv:1409.3440](https://arxiv.org/abs/1409.3440),
Thm. 3.7 recalls Bassa–Beelen's ordinarity of every original level
for every prime power parameter; Lemmas 2.5/2.6 give invariance
under extension of constants and inheritance by subfields with
the same full constants. In particular this argument also applies
to the refined \(r_0=27\) tower here, not just their explicit
\(r_0=3\) descent example. The existence of a zero-dimensional
divisor \(D\) of degree \(g-1\) for an ordinary curve over F2 or F3
is [Ballet–Ritzenthaler–Rolland, arXiv:0906.5216](https://arxiv.org/abs/0906.5216),
Proposition 4.3 (degree \(\gamma-1\) for p-rank \(\gamma\), here
\(\gamma=g\)). Only \(\ell(D)=0\) is used.

Set \(h=\lceil 3\log_p m\rceil\) and
\[
  C=(m+g-1-h)P_\infty.
\]
We choose the degree-m place E **for this C**, rather than starting
with an arbitrary E. Here \(g=O(m)\), \(m+g-1-h>2g-2\), and
\(\ell(C)=m-h\). For any nonzero \(f\in L(C)\), the zero divisor
has degree at most \(\deg C=O(m)\). Thus f vanishes at only
\(O(1)\) degree-m places. Excluding the union over all
\(p^{m-h}-1\) such f's removes \(O(p^m/m^3)\) candidates.
The count of all degree-m places is \((1+o(1))p^m/m\) uniformly
as \(g=O(m)\): Hasse–Weil over F_{p^m} gives
\(p^m+1+O(gp^{m/2})\) geometric points, and the sum of contributions
from proper divisor degrees is \(O((g+1)m p^{m/2})\).
So an E outside the union exists, and evaluation at E is
injective on \(L(C)\).

Take B linearly equivalent to \(D+\mathcal R\), choosing its
representative disjoint from E and all role places by weak
approximation (prescribe finitely many valuations). Let \(A=C-B\),
also disjoint from those places. The degree and dimensions are
\[
 \deg B=G+g-1,\qquad
 \deg A=m-G-h,\qquad
 \ell(A)=m-G-h+1-g .
\]
Evaluation of \(L(B)\) at the roles is injective because its
kernel \(L(B-\mathcal R)\) has dimension \(\ell(D)=0\). By
Riemann–Roch \(\ell(B)\ge G\), so this is an isomorphism.
Evaluation of \(L(A)\) at the roles is surjective because
\(\deg(A-\mathcal R)=m-2G-h>2g-2\) in the ranges below; Riemann–
Roch gives the dimension drop G. The same subtraction on C
shows its role evaluation is surjective. A, B and their spaces
need not be effective or nested in C: nonetheless E-evaluation
on either A or B is injective. For a nonzero f on one side
vanishing at E, multiply it by any nonzero element of the
other space. Both are regular at E, and the nonzero product
is in \(L(C)\) and vanishes at E, contradiction.

As before define \(\pi:K=\kappa(E)\to\prod_j\kappa(R_j)\) by
linear extension of role evaluation on the embedded \(L(C)(E)\).
For \(s\in L(A)(E)\) and \(v\in L(B)(E)\), the actual product
\(\pi(sv)\) is the product of their role residues, because
\(L(A)L(B)\subseteq L(C)\). Individual A/B elements do not
have to lie in \(L(C)\); their role values used here are
their *own* evaluations, preserving the product law.
The displacement fibre is an affine subset of \(L(A)(E)\)
cut out by G independent role coordinates (split into two
blocks at ternary degree-six places), hence common codimension
\[
                         c=2G+g+h-1
\]
inside K. This is the advertised saving of \(2g-O(\log m)\)
from the earlier one-pole deg≥2g surjectivity choice.

## 2. First genus above the target, then price only the places used

A limited number n of chosen role places, not the entire
available split locus, is what enters \(G\). Choose the
**first** refined genus at or above \(m/F\), and prescribe
\(n=\lfloor r m/F\rfloor\) for a fixed r below the asymptotic
ratio of available places to genus. If \(g\) overshoots, the
supply of places grows and the ledger changes only by the
additive \(g\) term in c. This avoids multiplying the whole place
budget by the maximum genus jump. All sufficiently large m
work; refined step jumps are at most \(p+o(1)\).

- **Binary.** \(F=24.1,r=.74\), and the previous place bound
  is \((.75-o(1))g\). Then \(g\le2.02m/24.1\), \(G=4n\), and
  \[
      \frac{c}{m}\le\frac{8(.74)+2.02}{24.1}+o(1)<\frac13.
  \]
  Also \(2G+2g<m-\Omega(m)\) for the surjectivity required
  above. Set d the largest even integer \(\le .437 n\).
  The bank bound is exactly the previous binary systematic
  bound with constant product palette and positive fixed
  exponent margin. The private width is bounded by
  \[
       \frac d2 \ge \frac{.437\cdot.74}{2\cdot24.1}m-O(1)
                  >m/150+\Omega(m).
  \]
- **Ternary.** \(F=165,r=4.3\), and the previous count is
  \((26/6-o(1))g\). Then \(g\le3.03m/165\), \(G=6n\), and
  \[
      \frac{c}{m}\le\frac{12(4.3)+3.03}{165}+o(1)<\frac13.
  \]
  Again \(2G+2g<m-\Omega(m)\). Set d the largest even integer
  \(\le .466 n\). The packed-role ternary bank still has a
  strict margin because \(2(.466)<\log_3(81/29)\). The
  private threshold satisfies
  \[
       \frac d2 \ge \frac{.466\cdot4.3}{330}m-O(1)
                  >m/166+\Omega(m).
  \]

Apply the constant product palette since \(3c<m-\Omega(m)\).
For both cases the number of types \(p^G\) is at most Q,
and the signed private and conditional bank proofs are
unchanged. A, B, E, generator, u palette and matching
displacements are all selected once before the input.

## 3. Uniform in degree for every fixed odd label prime

For each fixed p≥5 the identical framework gives, in particular,
width \(Q^{1/(55p)}\) over all data rings, with \(Q=p^m\) and
all sufficiently large m. Together with the stronger separate
estimate for p=3 this gives \(Q^{1/(56p)}\) for every fixed odd
label prime. Constants and the large-m cutoff may depend on p.

Take the original parameter \(r_0=p^p\), so the constant
extension has degree \(2p\), and the same Frobenius flag
\((\sigma+I)^p=0\) gives degree-p refinements. Ordinarity,
genus jumps \(p+o(1)\), and field/place setup all hold as before
for this fixed parameter. The full split locus has at least
\((p^p-1)(p^p)^j p^h\) points over \(\mathbb F_{p^{2p}}\)
at h steps beyond level j. Inside it, the \(\mathbb F_{p^p}\)
chains branch at most once per original step (trace \(2x\));
the \(\mathbb F_{p^2}\) chains branch at most p times because
\(x\mapsto x^{p^p}\) equals \(x\mapsto x^p\) on this subfield.
Even after the bounded h intermediate steps both subsets are
\(o((p^p)^j p^h)\), and the proper subfields all lie in their
union. Thus the supply of degree-\(2p\) places is
\(((p^p-1)/(2p)-o(1))g>p^2 g\) eventually.

Let \(n=\lfloor m/(12.2p)\rfloor\) and take the first genus
\(g\ge n/p^2\); then \(g\le(p+.1)n/p^2\) for large m. At
each of n such places pack all \(p-1\) nonzero-symbol roles into
disjoint two-dimensional Fp-coordinate blocks of its degree
\(2p\) residue, with two spare coordinates. Prescribe common
displacement residues on role \(\eta\) as \(-t_\eta/\eta\)
and on spare coordinates as zero. Lift each code symbol as
a scalar in its place residue field, so all block projections
commute with multiplication by it. This is the same packed
construction as §2 and preserves both the matching and the
conditional type-overhead \(p^{-2\mathrm{wt}(c_z)}\) for
relative codeword \(c_z\). Interpret all blocks in the label
field, not as scalings over the data ring.

Use \(G=2pn\), and the same ordinary divisors to achieve
\(c=2G+g+O(\log m)\). We have
\[
  \frac{c}{m}\le
  \frac{4p+(p+.1)/p^2}{12.2p}+o(1)<\frac13,\qquad
  \frac{2G+2g}{m}<1-\Omega_p(1).
\]
Choose d the largest even integer \(\le .45n\), and the
unrestricted random ternary/odd-prime generator averaged
by conditional expectation, giving the relative bank bound
\[
  O\left(p^{2d}\left(\frac{1+(p-1)/p^2}{p}\right)^n\right).
\]
This decays exponentially since
\(-\log_p((1+(p-1)/p^2)/p)>.9\) for every p≥5: the left
side is increasing and \(125^{10}>29^{10}5^9\). The private
width exponent has
\(d/2\ge .225 m/(12.2 p)-O(1)>m/(55p)+\Omega_p(m)\).
