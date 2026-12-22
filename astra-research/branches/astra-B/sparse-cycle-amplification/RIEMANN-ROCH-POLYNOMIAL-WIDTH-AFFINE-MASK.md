# Polynomial-width affine-incidence multiplication via Riemann–Roch evaluation

**Theorem (analytic; audit requested).** Fix \(s=81\). For every
sufficiently large integer m put \(r=s^m\) and \(Q=r^2=3^{8m}\).
Let A have one independent row per affine line \((a,b)\in F_Q^2\),
B one independent column per affine point \((x,y)\in F_Q^2\),
and require precisely the output pairs \(y=ax+b\). Uniformly over
\(1\le w\le Q^{1/10000}\), with each requested output the ordered dot
product of width w, there is an exact signed-ternary circuit over
every associative unital data ring using
\[
                        Q^3+O(Q^{3-\epsilon})
\]
ordered data products for an absolute \(\epsilon>0\). All coefficient
identities are ordinary, not border; the finite label fields and
function fields never act on the data. Over fields \(Q^3\) is the
output flattening lower bound for this very mask. This asserts neither
an arithmetic-operation count nor a new dense multiplication result.
The label orders form \(3^{8m}\) for all large m; one cannot pad
arbitrarily between finite-field incidence masks. No result for all
odd label orders is implicit. This is a polynomial-width strengthening
of the local norm-one incidence construction, whose previous code
prescription gave only subpolynomial widths.

The dense theorem of [Uznański, 16 December 2026](https://github.com/izulin/thinmatmul)
is stronger for dense ordinary shapes. It does not by itself
give \(Q^3+o(Q^3)\) products for these specified physical
incidences among \(Q^2\) rows and \(Q^2\) columns. In particular,
pricing the dense rectangular hulls would be a different
calculation on this C4-free mask.

## 1. Tower and evaluation budget

Use the García–Stichtenoth tower over \(F_{81}\)
([García–Stichtenoth 1996, J. Number Theory](https://doi.org/10.1006/jnth.1996.0147),
second tower; successive equations
\(x_{i+1}^9+x_{i+1}=x_i^9/(x_i^8+1)\)). Its genera g increase
unboundedly, the step degree is 9, and the number of rational
places is \((8+o(1))g\). The next stage has at most nine times
as many rational places (each lies over a rational place, with
at most nine above any one). Therefore the next genus is at
most \((9+o(1))g\), sufficient here without a genus formula.
For each sufficiently large m, take the largest stage with
\(g\le m/64\); the next genus is at most \(10g\) for large
stages, so
\[
                            m/640<g\le m/64 .
\]
Set \(n=3g\). Choose \(2n\) distinct rational places \(P_{i,\eta}\)
with \(1\le i\le n\) and \(\eta\in\{1,-1\}\subset F_3\),
and one additional rational pole \(P_\infty\).

There is a place E of degree m on this stage for all sufficiently
large m. In detail the Hasse–Weil bound over every extension gives
\(|N_j-(s^j+1)|\le2g s^{j/2}\), where \(N_j\) counts points over
\(F_{s^j}\). If \(B_m\) counts degree-m places, then
\(N_j=\sum_{d\mid j}dB_d\), so alternatively by Möbius inversion
or subtraction of all proper divisors,
\[
 mB_m \ \ge\ s^m+1-2g s^{m/2}
                -\sum_{d\mid m,\ d<m}(s^d+1+2g s^{d/2})>0
\]
for large m. Here \(g=O(m)\), and \(d\le m/2\) on the sum, so
the total error is \(O(m(g+1)s^{m/2})\). E is distinct from all
chosen rational places because \(m>1\). Identify its residue field
with \(F_r\).

Define divisors
\[
  B=(2n+2g-1)P_\infty=(8g-1)P_\infty,\qquad
  A=(m-8g)P_\infty,\qquad A+B=(m-1)P_\infty.
\]
Evaluation at E is injective on \(L(A+B)\): its kernel is
\(L(A+B-E)=0\) by negative degree. This includes \(L(A),L(B)\)
as subspaces. Evaluation at the \(2n\) rational places is
surjective on both \(L(B)\) and \(L(A)\): subtracting their sum
leaves degree at least \(2g-1\) for each divisor, so Riemann–Roch
gives rank \(2n\) by taking dimensions. In particular
\(\dim_{F_s}L(A)=m-9g+1\).
Define a simultaneous \(F_s\)-linear map \(P:F_r\to F_s^{2n}\)
by extending rational-place evaluation from the image of
\(L(A+B)\) at E (injective at E makes it well-defined). The same
extension is used for every coordinate and every t.

Choose \(\omega\in F_Q\setminus F_r\), and extend P componentwise
in the basis \(1,\omega\), now writing each component
\(P_{i,\eta}:F_Q\to F_s^2\). The joint map is surjective, so a
uniform label \(t\in F_Q\) has all \(2n\) block coordinates
independently uniform in \(F_s^2\). We do not assert
multiplicativity of arbitrary extensions of P. The exact limited
identity we need is:
\[
       P_{i,\eta}(z\lambda)=P_{i,\eta}(z)\lambda_{i,\eta}
       \quad\text{for }z\in L(A)(E)+\omega L(A)(E),\
                         \lambda\in L(B)(E),
\]
where \(\lambda_{i,\eta}\) is the rational-place evaluation of
the unique preimage of \(\lambda\) in \(L(B)\).
Indeed multiplication in the function field sends
\(L(A)L(B)\) into \(L(A+B)\), and at all of the chosen places
evaluation of such functions preserves multiplication. The two
components of z times \(\lambda\in F_r\) are covered separately.
The evaluations being performed in a subfield of the labels,
rather than at unrelated residues, are essential.

## 2. A linear-size private index and exponentially thin types

Let \(C\le F_3^n\) be a ternary linear code of even dimension d,
the largest even integer \(\le(2/5)n\), and distance at least
\(\lceil n/5\rceil\). The elementary greedy Gilbert–Varshamov
argument works for all large n: the forbidden union of balls of
radius \(\lceil n/5\rceil-1\) around current words has size
\(3^{d_{\rm current}}\sum_{j<\lceil n/5\rceil}{n\choose j}2^j<3^n\)
since \(H_3(1/5)=H_2(1/5)/\log_2 3+(1/5)\log_3 2
=0.58167\ldots<3/5\). Generators can be chosen by exhaustive
lexicographic avoidance. Lift each c to \(L(B)\) using a fixed
\(F_s\)-linear interpolation section that assigns its symbol
\(c_i\) to **both** rational places \(P_{i,+},P_{i,-}\).
Evaluate at E to get a ternary-linear subspace \(V\subset F_r\)
of size \(k=3^d\), with no collision because both the interpolation
section and E-evaluation are injective on these symbols.

For each type \(t\in F_Q\), constrain z to the affine system
\[
 z\in L(A)(E)+\omega L(A)(E),\qquad
 P_{i,\eta}(z)=-P_{i,\eta}(t)/\eta\quad(1\le i\le n,\ \eta=\pm1).
\]
The right sides are arbitrary and feasible because of the
surjectivity on \(L(A)\) proved above. The exact \(F_s\)-codimension
in \(F_Q\) is \(2(9g-1)+4n=30g-2\). This is
\(\le(30/64)m-2 < m/2\) with linear slack. The norm-one
circle contains a z in every such fiber. Indeed each nontrivial
additive character sum on the norm-one circle is a signed
Kloosterman sum of absolute value at most \(2\sqrt r\) (the explicit
norm/trace count proof in MULTI-DIAGONAL-AFFINE-SUBEXP-DECODER.md
§1 applies without change). Character orthogonality for a
codimension-K affine system therefore gives at least
\((r+1)/s^K-2\sqrt r>0\) points. Fixed label arithmetic alone is
used for this choice. For example enumerate the norm-one circle
and take the first solution for each t.

For \(0\ne\lambda\in V\) with codeword c, any nonzero symbol \(c_i\)
equals one of \(\eta=1,-1\). The restricted multiplication identity
gives \(P_{i,c_i}(t+z\lambda)=0\). At least
\(j_0=\lceil n/5\rceil\) distinct groups i thus have a zero in one
of their two blocks. Let S comprise all labels with this property.
By independent uniform block coordinates, taking a union bound
over groups and \(\eta\) choices,
\[
  |S|/Q\ \le\ {n\choose j_0}2^{j_0}s^{-2j_0}
       \ \le\ 2^n(2/81^2)^{n/5}\ =\ 3^{-\rho n},\qquad
  \rho=8/5-(6/5)\log_3 2=0.84288\ldots.
\]
This choice of S is independent of t, independently chosen z,
or the later position within a matching. It meets every punctured
set \(t+z(V\setminus\{0\})\).

## 3. Physical affine matching and the rank ledger

Write \(f(a)=-\bar a\), where bar is conjugation over \(F_r\).
For given t use the norm-one element \(u=f(z)\) so \(f(u)=z\),
and partition all slopes a into additive cosets \(a_0+uV\).
For the slopes of one coset put \(x_i=f(a_i)+t=c a_i+\nu\),
with \(c=f(u)/u\), \(\nu=f(a_0)+t-ca_0\). Both lists are
injective. Use the same intercept center \(\beta_0\in F_Q\) for
all k pairs in one matching, with
\[
 b_i=\beta_0-\nu a_i-ca_i^2/2,\qquad y_i=a_i x_i+b_i.
\]
The division by 2 is label arithmetic in characteristic 3 only.
For each prescribed slope and x there is one type \(t=x-f(a)\),
one coset, and one \(\beta_0\) for each b. Therefore these matchings
partition the exact \(Q^3\) affine incidences, not their filled
rectangular hulls.

For a crossing from \(i\) to \(j\), write \(a_j-a_i=u\lambda\),
\(0\ne\lambda\in V\). Its quotient type lies in S, because
\(x_j-f(a_i)=t+z\lambda\). Its incidence offset is
\[
     y_j-a_i x_j-b_i=c(a_j-a_i)^2/2=-\lambda^2/2,
\]
as \(u f(u)=-1\). This is nonzero and belongs to the single
global set \(D=\{-\lambda^2/2:0\ne\lambda\in V\}\) of size
\((k-1)/2\). For each pair of type and offset choose the physical
line slope/intercept freely, after which x and y are fixed.
Thus the physical correction pool contains at most \(Q^2|S||D|\)
ordered row-column pairs, with no lost dependence on u or t.

Because d is even, \(k\) is the square of a power of 3.
Apply the signed multilane private matching tape from C892 §1
to each k-position matching, requiring \(w\le\sqrt{k}+1\).
It uses \(k+(w-1)\sqrt{k}\) private products with signed-ternary
forms and cancels all matched wrong lane terms. Its errors are
only on ordered cross pairs. For each physical pair in our
global pool compute at most \(w^2\) literal lane monomials once.
Every requested output uses one matching, so the signed bank
coefficient argument from C892 still applies, and no division
or scalar from any coefficient field is evaluated on data.
The rank ledger is
\[
 {R\over Q^3}\ \le\ 1+\frac{w-1}{\sqrt{k}}
               +w^2|D||S|/Q .
\]
For \(w\le Q^{1/10000}=3^{.0008m}\), the strict genus lower
bound gives \(d/2>(3/5)(m/640)-1=.0009375m-1\), and the
private term decays as \(O(3^{-.0001375m})\). In particular
\(w\le\sqrt{k}\) eventually. Since \(k\le3^{.4n}\), the bank
term is at most \(3^{(.8-\rho)n}\), also a fixed negative power
of Q as \(n>3m/640\). For example \(\epsilon=10^{-5}\) is
conservative. Width one can simply use the \(Q^3\) individual
products. All choices of labels, subspaces, code and memberships
can be made by deterministic finite search and linear algebra;
we make no running-time claim about the setup or evaluation of
the full linear circuit.

## 4. Larger label scope: all square powers of 3

The main conclusion also holds for \(Q=3^{2m}\) for **every** large m
with the same conservative exponent \(1/10000\) (indeed \(1/9000\)
works in this version), not only the subsequence \(3^{8m}\).
Use the same explicit tower equations over the prime constant field
\(F_3\) instead of \(F_{81}\). The pole of \(x_1\) is rational of
order one and stays totally ramified with all residue fields \(F_3\):
at a simple pole of \(x_i\) the next right hand side has simple pole,
so for any place P' above it \(9v_{P'}(x_{i+1})=-e(P'/P)\).
Hence the extension has degree 9, the ramification index is 9,
the next pole again simple, and the residue field is unchanged.
The tower thus has full constants \(F_3\). Constant extension to
\(F_{81}\) recovers the above tower and preserves the genera.

There are at least \(16\cdot9^{j-1}\) **degree four** places on the
jth stage over \(F_3\), more than \((16/9-o(1))g\). Indeed in
\(F_{81}\) there are 64 values \(x_1\notin F_9\) whose trace to
\(F_9\) is nonzero (the two disallowed sets both have 9 elements
and meet only at 0). At each such point the right hand side
is \(x_i^{10}/(x_i^9+x_i)\in F_9^\times\).
The trace equation for the next variable has nine distinct
solutions over \(F_{81}\), again of nonzero trace, so those points
split completely at every step. Their \(x_1\) coordinates have
degree exactly four over \(F_3\), hence so do their Frobenius
orbits as points over \(F_{81}\); divide their total
\(64\cdot9^{j-1}\) by four. To compare to genus use the usual
genus estimate \(g\le9^j\) for this indexing of the second tower
(or its standard exact genus formula); only an asymptotic upper
bound \((1+o(1))9^j\) is needed here.

Take \(n=\lfloor4g/5\rfloor\) and \(2n\) such degree-four places.
There is again a degree-m E over \(F_3\) by the same Weil bound,
and the rational pole \(P_\infty\) is available. Replace
\(B\) by \((8n+2g-1)P_\infty\), put \(A+B=(m-1)P_\infty\),
and use residue-field evaluation \(P_{i,\eta}:F_{3^{2m}}\to F_{81}^2\)
after independent identifications at the degree-four places.
At each place the two role symbols \(\eta=\pm1\) and code entries
still lie in the same canonical prime subfield; the four-degree
label coordinates are not regarded as degree-one \(F_3\) constraints.
Riemann–Roch subtraction of the \(2n\) degree-four places now has
degree \(8n\), keeps the same surjectivity, and the prescribed
norm-one fiber codimension over \(F_3\) is
\[
  2((8n+2g-1)+g)+16n=32n+6g-2\le31.6g-2<m/2
\]
for the same choice \(g\le m/64\). Products still evaluate
multiplicatively on \(L(A)\cdot L(B)\); the common ambient
\(\omega\) only provides coordinates in the two-dimensional
space over the field at E, and does not have to be a constant
function in the tower. Each block has exactly \(81^2\) values,
so the same thin-set exponent \(\rho\) and physical ledger apply.

Now \(g>m/640\), \(n>m/800-1\), and \(d/2\ge .2n-1\),
so \(\sqrt{k}>3^{.00025m-O(1)}\). For \(w\le Q^{1/9000}\)
the relative private excess decays as \(O(3^{-m/36000})\).
The bank still decays at least as \(3^{-(\rho-.8)n}\).
Both are genuine power savings in \(Q=3^{2m}\). This still does
not include odd exponents of the label prime.

## Finite exact replay and its scope

Run PYTHONDONTWRITEBYTECODE=1 python3 replay_rr_affine_mask.py.
A genus-zero finite fixture uses four rational places over F9,
a degree-five place, polynomial representatives of A-degree at
most 1 and B-degree at most 3, a nonconstant norm-one z, the
two-symbol ternary interpolation section, and 81 actual type
vectors with nonempty prescribed fibers. It independently checks
2,592 product evaluation components, 17,496 physical cross
geometry coefficients/offsets and 2,187 complete \(M_2(\mathbb Z)\)
ordered dot outputs with signed multilane error restoration.
The fixture is not a finite simulation of the tower's norm-one
equidistribution or the exponent: those are proven above.
