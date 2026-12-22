# Positive-data-characteristic corollary of the coupled incidence bank

**Theorem (analytic; audit requested).** Fix positive characteristic
M for the associative unital data ring. For sufficiently large
\(Q=2^m\) respectively \(Q=3^m\), all extension degrees m, the
affine-incidence masked product \(y=ax+b\) of width
\(w\le Q^{1/300}\) respectively \(w\le Q^{1/750}\) has an explicit
ordinary exact bilinear circuit using \(Q^3+O_M(Q^{3-\eta})\)
products for some \(\eta>0\). The data coefficients are in the
prime subring \(\mathbb Z/M\), not necessarily signed ternary.
Both label primes are allowed for any such fixed M, not just
aligned with the data. The wider bounds do not extend to an
unrestricted characteristic-zero data ring; the signed ternary
result in RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md remains
independent. There is no total arithmetic bound.

## 1. Difference keys in a mixed-label private trace tape

Use the refined RR / inverse geometry and its coupled offset
accounting exactly as in RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md.
Only replace the private matching tape and its lane-monomial bank.
For a fixed data prime power \(r^b\), use C903's trace scheme in
an auxiliary label field of cardinality q whose characteristic
is r, with shared shadow helper size \(D=O(q^{1-\delta})\) and
fixed-width range \(w\le q^\beta\) for any fixed \(\beta<1\).
For a physical matching of size \(k=p^d\), its positions are
indexed by \(v\in F_p^d\), here p is the affine label prime
2 or 3. Encode each p-digit in prime data coordinates:
for p2, a 0/1 digit directly in F_r; for p3 and r≥3, 0/1/2
directly; for p3 and r=2, use two bits. All position labels
are distinct in the resulting F_r-vector space.

As in ODD-PRIME-RELATIVE-LABEL-BANK.md, choose a fixed list of
linear maps to \(F_q\), with \(q\asymp k^\lambda\) for
\(\lambda>1\) arbitrarily close to one, and partition the
p-ary index strings into a constant number of classes on each
of which its own map is injective. For a residual set of s
distinct strings, random linear map leaves at most \(s^2/(2q)\)
after taking one label per image, by pair-collision counting;
conditional expectation yields a deterministic choice. The
same list/partition is used on every physical matching.
The two disjoint helper tapes on each class give total
\(k+O(q^{1-\delta})=k+o(k)\) private products across all
classes, when \(\lambda(1-\delta)<1\). No assumption is
made that an injection of the entire wrong-characteristic
label group is additive.

For a fixed affine relative index \(z=v'-v\in F_p^d\),
digit differences in the chosen data-coordinate encoding admit
at most \(D_p^{\mathrm{wt}(z)}\) alternatives, with \(D_2=2\)
and \(D_3=3\). In the binary case, on a nonzero digit the
difference is labelled +1 or −1. In the ternary case for r≥3
there are at most two signed integer differences on a nonzero
digit (using 0,1,2 with wrap by three), and for r=2 there are
at most three bit-vector differences from the three ordered
digit pairs with the fixed nonzero ternary difference. On
zero digits the difference is always zero. The linear map on
the encoding coordinates cannot increase this count.
Together with the class index, the actual relative trace label
\(d_0\) and the relative evaluation point \(u\in F_q\) specify
the two literal gate factors at u and \(u-d_0\).
There are at most q values of u, and at most
\(D_p^{\mathrm{wt}(z)}\) choices of \(d_0\), even if some poles
force zero factors. These shapes do not depend on physical
coset reference, decoder weight, type t, or chosen helper tape.
The charge per crossing pair is thus bounded by a constant times
\(q D_p^{\mathrm{wt}(z)}\), not w².

## 2. Coupled field geometry and systematic estimate

In the refined RR construction, a nonzero relative index z
gives forced-zero type roles with quotient fraction
\(s_0^{-\mathrm{wt}(c_z)}\), where \(s_0=16\) for p2,
\(s_0=729\) for p3, and \(c_z\) is the codeword.
Its physical offset count is at most \(2^{\mathrm{wt}(z)}\)
by the binary polar intercept, or exactly one by the
symmetric ternary intercept. Thus the global bank relative price
is bounded by a fixed constant times
\[
  q\sum_{z\ne0} Z^{\mathrm{wt}(z)}s_0^{-\mathrm{wt}(c_z)},
   \qquad
   Z=4\quad(p=2),\qquad Z=3\quad(p=3).
\]
The two digit factors in Z=4 are distinct: one counts physical
offsets and one counts algebraic data-label differences. They
are not assumed independent; their product is a valid upper
bound on the number of jointly realized pairs. When they agree
more often the price may be smaller. No extra factor of k
for the physical matching or class count (constant) is needed.

Take systematic code \(c_z=(z,h(z))\) over F_p. Uniform random
linear h gives expected value of the sum
\[
  \left((1+(p-1)Z/s_0)^d-1\right)
                    \left({1+(p-1)/s_0\over p}\right)^{n-d}.
\]
As before, choose the columns of h by conditional expectations.
The systematic block guarantees injectivity.
Write \(d=\gamma n+O(1)\). For binary labels take \(\gamma=.40\):
the required strict exponent inequality
\[
   \gamma\big(\lambda+\log_2(5/4)+\log_2(32/17)\big)
                                      <\log_2(32/17)
\]
holds at \(\lambda=1\) with slack. For ternary labels take
\(\gamma=.49\): the inequality
\[
  \gamma\big(\lambda+\log_3(1+6/729)+\log_3(2187/731)\big)
                                    <\log_3(2187/731)
\]
also holds at \(\lambda=1\) with slack. Choose \(\beta<1\)
sufficiently near 1 for the widths below. After obtaining
\(\delta>0\) from the private trace tape, choose \(\lambda>1\)
sufficiently close to 1 both for the displayed strict inequality
and for \(\lambda(1-\delta)<1\). Allowed degrees for q can
approximate \(k^\lambda\) within constant factors for fixed r,b,
as in the binary/odd private trace construction.

The refined tower guarantees \(n>.7(4m/315)-O(1)\) in binary
and \(n>2m/676\) in ternary. Thus \(\log_p k=d\)
is larger than \(.003555\ldots\,m-O(1)\) in binary and
\(.0014497\ldots\,m-O(1)\) in ternary. Fixed \(\beta<1\)
can therefore be chosen so \(w\le Q^{1/300}\) or
\(w\le Q^{1/750}\), respectively, fits \(q^\beta\) with strict
power slack. Both the private and bank overhangs are then fixed
negative powers of Q. Combine fixed prime-power data factors
by CRT after zero-padding the bilinear gate lists to their
maximum length. Component formulas compute exactly the same
specified ordered incidence outputs, so polynomial coefficients
agree after CRT. This argument never computes a data product in
the large auxiliary field or Galois ring.
