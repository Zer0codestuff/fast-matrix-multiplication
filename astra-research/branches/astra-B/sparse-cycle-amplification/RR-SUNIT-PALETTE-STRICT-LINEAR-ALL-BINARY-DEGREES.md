# Literal affine incidence, all binary label degrees: simultaneous polynomial width, leading products, and strict output-linear work

**Candidate for independent audit, not a notification.** For every sufficiently
large \(m\), let \(Q=2^m\) and request the independent-lane masked matrix
product on the literal affine incidence graph
\(y=ax+b\) between the \(Q^2\) lines and the \(Q^2\) points. Over every
associative unital data ring and uniformly at widths
\(1\le w\le Q^{1/10^{10}}\), there is an exact circuit with
\[
      Q^3+O(Q^{3-1/10^{10}})\quad\text{ordered paired data products},
      \qquad O(Q^3)\quad\text{total scalar operations}.
\]
Fixed integer scalings are unit-cost. This is every sufficiently large
label degree, including primes: no divisibility by a tile field degree.
No interpolation limit, characteristic restriction on the data, uniform
bit/setup bound, dense-multiplication claim, or publication. Constants
are fixed (large) throughout.

The new step is a **place-group palette of reciprocal functions**, not a
small subfield, and not only constraining one displacement side. The
identity \(s_t r_t=1\) holds in a function field for all selected types
while both numerator and reciprocal lie in declared common pole
envelopes of degree \(O(g)\). Random role projections and a shattering
argument find enough usable common types without making each function
match all of a separately prescribed collection of residue coordinates.

## 1. Tower and many reciprocal functions of controlled poles

Use the second [García–Stichtenoth tower](https://doi.org/10.1006/jnth.1996.0147)
defined over \(\mathbb F_2\):
\(x_{j+1}^{r_0}+x_{j+1}=x_j^{r_0}/(x_j^{r_0-1}+1)\),
with \(r_0=2^{16}\) and \(b=32\). It has a rational place \(P_\infty\)
over the initial pole, by the simple-pole total-ramification induction,
so the full constant field is \(\mathbb F_2\). The standard
constant extension to \(\mathbb F_{r_0^2}\) has genus at most
\(r_0^j\) in the original levels (use the same indexing as in the
previously audited refined tower note). At each step over these
constants the additive group of roots is \(\mathbb F_{r_0}\);
constant Frobenius has order dividing 16 on it and
\((\sigma+I)^{16}=0\). Its invariant binary flag gives intermediate
binary degree-two descents, by taking the fixed fields of
\(H\rtimes\operatorname{Gal}(\mathbb F_{r_0^2}/\mathbb F_2)\)
for the stable subgroups \(H\), just as in
RR-REFINED-TOWER-BINARY-TERNARY-AFFINE-MASK.md. No original
F2 tower step is assumed Galois. Hurwitz bounds the genus at a
refined level h steps beyond j by \(r_0^j2^h+1\).

The split starting values are the \(r_0^2-r_0\) elements of nonzero
trace to \(\mathbb F_{r_0}\), all of full degree 32 since this
extension degree is a power of 2. At every original step the
right-hand side is norm divided by trace, nonzero in
\(\mathbb F_{r_0}\), and each of the \(r_0\) next solutions has
nonzero trace; the split supply at refined level is at least
\((r_0-1)r_0^j2^h\) over the extended constants. Each place in that
locus descends in an orbit of exactly 32 (already forced by
\(x_1\)). Thus at all sufficiently high refined levels the number
of degree-32 supply places over \(\mathbb F_2\) is at least
\(2000g\), where \(g\) is the genus. The extended rational place
ratio tends to \(r_0-1\) by [Drinfeld–Vlăduţ](https://doi.org/10.1007/BF01083182).
The successive genus ratios are consequently eventually at most
2.1, since a degree-2 extension has at most twice as many rational
places above the old rational places. The genera tend to infinity.

Set \(F=10^8\); for every sufficiently large m choose the first
refined genus \(g\ge m/F\), hence \(g\le2.1m/F\). Out of the supply
choose \(N=8g\) places and let \(\mathcal U\) be their sum. Keep at
least \(R=1900g\) fresh degree-32 role-place options, disjoint from
\(\mathcal U\) and \(P_\infty\).

Take all sums of exactly \(N/2\) selected supply places and group
them by their ordinary divisor class. Translation by a fixed
degree-\(bN/2\) divisor injects these classes into the rational
Jacobian group, of size at most \((1+\sqrt2)^{2g}<2^{3g}\)
by the Weil bounds. Pick a largest class and a representative
sum \(D_0\) among those subsets. Each sum \(D_*\) in that class
has \(D_*-D_0=\operatorname{div}(s)\) for a function over the
base field; these functions are distinct, and can be taken
uniquely since \(\mathbb F_2^\times=\{1\}\). If working in the
geometric Picard group instead, rationality of the principal
ratio follows by constant-field descent (Hilbert 90); the
rational divisor class quotient here already supplies the ratio.
Discard the one constant \(s=1\). The resulting set \(\mathscr S\)
has size
\[
        L \ge 2^{5g}/(8g+1)-1 .
\]
For every member,
\[
  \operatorname{poles}(s)\le D_0,\qquad
  \operatorname{poles}(1/s)\le\mathcal U,\qquad s\,(1/s)=1 .
\]
At every role place both functions are nonzero and regular. No
cost involving degree-m inversion or possible coincident poles
is hidden in these statements.

## 2. Shatter common projected inverse types

Select \(n=g\) distinct roles uniformly without replacement from the R
options. At each sampled role choose an independent uniform linear
functional \(\pi_i:\kappa(P_i)\to\mathbb F_2\). For any
\(t\in\mathbb F_2^n\) let \(Z_t\) count the functions s satisfying
\(\pi_i(s(P_i))=\pi_i(1/s(P_i))=t_i\) for all i.
At any place the two residues are nonzero; either they are binary
linearly independent or they coincide, so the probability is always
at least \(1/4\) for each required bit. Thus
\(\mathbb E Z_t\ge L4^{-n}\), uniformly in t.

There are at most \(O(L)\) ordered pairs \((s,s')\) for which
\(s,1/s,s',1/s'\) are globally linearly dependent over \(\mathbb F_2\).
Indeed \(s,1/s\) are independent for nonconstant s. Any nonzero
coefficient relation must use \(s'\) or \(1/s'\), and after
multiplication by \(s'\) has degree at most two in \(s'\). There
are only 15 possible relations. Allow probability at most one
for each globally dependent pair.

For an independent pair, at a degree-b role P let \(r_P\) denote
the rank of its four residues over \(\mathbb F_2\).
Conditional on choosing P, joint acceptance costs at most
\(2^{-r_P}=2^{-4} 2^{4-r_P}\). The factor \(2^{4-r_P}-1\) counts
**exactly** the nonzero binary relations among those residues.
Each nonzero binary combination of the four functions has its
poles bounded by the same \(\mathcal U\) (max, not sum, of local
pole orders). Its degree of zeros is at most \(bN\), so it can
vanish at at most N of the stated degree-b roles. Consequently
at every sequential sampling step, even conditional on all
previous choices and acceptance, the conditional average upper
factor is at most \(1+15N/(R-n)\). This yields
\[
 \mathbb E Z_t^2\le C L +
  L^2 16^{-n}(1+15N/(R-n))^n,\qquad
 \Pr(Z_t>0)\ge
 \frac1{CL^{-1}16^n+(1+15N/(R-n))^n}.
\]
Here \(CL^{-1}16^n=o(1)\), and \(1+15N/(R-n)\le
1+120/1899<2^{.09}\). Hence some choice realizes at least
\(2^{.91n-1}\) types. By the elementary Sauer–Shelah counting
bound, a family with no fully shattered set of size
\(n'=\lfloor .3g\rfloor\) has at most
\(\sum_{i<n'}\binom ni\le 2^{H_2(.3)n}<2^{.882n}\)
patterns. For completeness, the bound is by induction:
project off one coordinate, count distinct projections plus
those for which both extensions exist; the first family
retains the original shattering bound, the second loses one.
Retain exactly \(n'\) shattered role coordinates and choose
one reciprocal pair for every projected type.
Every retained \(\pi_i\) is nonzero (both target bits occur).
The proof is existential and finite; exhaustive setup before
any data is a deterministic implementation if needed.

## 3. Identical bilinear tiles embedded in every real label field

Define the effective role interpolation divisor
\(B=(bn'+2g)P_\infty\). Riemann–Roch evaluation from \(L(B)\)
onto the full retained role fields follows by subtracting
the role divisor: the degree remains \(2g>2g-2\). Lift any
binary linear code of length \(n'\) to a binary linear vector
space \(V\subset L(B)\) by a section of that evaluation,
regarding each code bit as the residue scalar 0 or 1.

Let
\[
  A=L(D_0+B),\qquad X=L(\mathcal U+B),\qquad
  C=L(D_0+\mathcal U+2B).
\]
Choose a degree-m place E. Existence for all sufficiently large m
follows from Hasse–Weil \(N_m\ge2^m+1-2g2^{m/2}\) and summing
the upper bounds for proper divisor degrees (at most
\(O((g+1)m2^{m/2})\)); here \(g=O(m)\). E is disjoint from the
divisors and roles for \(m>b\). Since \(\deg(D_0+\mathcal U+2B)<m\),
evaluation at E is injective on C, and on A,X,B contained in
it. Thus view A,X,C as binary subspaces of the actual
\(K=\kappa(E)=\mathbb F_{2^m}\). Actual field multiplication
of A and X lands in C by the declared divisors, and is the
same bilinear law as multiplication of the corresponding functions.

Use representatives \(a_0,x_0,\gamma\) modulo A,X,C respectively.
Within each tile the embeddings are
\[
 a=a_0+\alpha,\quad b=\gamma+\beta-\alpha x_0,\qquad
 x=x_0+\xi,\quad y=\gamma+\upsilon+a_0x_0+a_0\xi.
\]
Their residual is \(y-ax-b=\upsilon-\beta-\alpha\xi\).
Both embeddings are injective. For a requested output the two
input cosets are fixed, then \(\gamma\) is fixed by the coset
of \(b+\alpha x_0\). Hence these are identical literal local
incidence tensors, partitioning **all** physical edges once;
row/point overlap between different tiles is harmless. There
are \(I=2^{3m-q}\) tiles of \(2^q\) edges each, with
\(q=\dim A+\dim X+\dim C\). By Riemann–Roch
\[
     q=2(\deg D_0+\deg\mathcal U+2\deg B)+3-3g
          \le 820g
\]
for large g. Also \(q/g\) is bounded away from zero. The same
template matrices may therefore be compiled once and used over
all tile columns.

## 4. Packet partition, literal ordered bank, and linear stages

Let \(\pi\) be evaluation followed by the retained projections,
on each of A and X. It is onto on both since \(L(B)\) is
contained in both and its evaluation is onto. In a local tile
use normalized labels (a,x,b) and type \(t=\pi(x)-\pi(a)\).
Choose the reciprocal functions \(s_t,r_t\) above and their
values at E. At role i,
\(\pi_i(s_t v)=\pi_i(r_t v)=t_i v_i\) for \(v\in V\).
So \(s_tV\subset A,r_tV\subset X\), \(s_t r_t=1\) literally,
and both translations preserve t. For a fixed t choose
representatives \(x_c\) of \(X/r_t V\).
If \(h(v)\) is the binary polar quadratic
\(\sum_{i<j} v_i v_j b_i b_j\) with binary basis coordinates
\(v_i\) of v and basis functions \(b_i\) of V, the matching is
\[
 a_v=a_c+s_t v,\qquad x_v=x_c+r_t v,\qquad
 b_v=b_c-s_t x_c v+h(v).
\]
The two legs are injective, and all outputs of a fixed t are
partitioned: x fixes \(x_c,v\), then the other two centers are
uniquely recovered by undoing these equations. Every intercept
shift belongs to C, since \(s_t v\in A,x_c\in X\) and
\(v_iv_j=(s_t v_i)(r_t v_j)\) for any basis functions.
An ordered crossing from left index u to right index z has
the literal type and offset
\[
 \sigma=t+\pi(r_t(z-u)),\qquad
 e=y_z-a_u x_z-b_u=(z-u)z+h(z)-h(u).
\]
Thus \(\sigma_i=0\) on every nonzero role coordinate of
\(\delta=z-u\), and e is independent of t. Writing \(\delta\)
in the binary basis \((b_i)\), the last expression varies with u
only by a sum \(\sum_i\delta_i u_i b_i^2\).
This is because the off-diagonal terms of \(\delta u\) cancel
those in the polar derivative, leaving at most
\(2^{\mathrm{wt}_{\mathrm{basis}}(\delta)}\) possible offsets.
This is the same ordered crossing as the original individual gate
pair; no data-ring factor is transposed.

Use an even \(d=2\lfloor.095n'\rfloor\) and \(k=2^d\), and the
signed C892 local tape: one private product per matching output,
plus \((w-1)\sqrt{k}\) shared products per matching, valid
for \(w\le\sqrt{k}\). Every extraneous monomial is a product
of ordered raw lanes at two distinct matching endpoints.
Include a bank of full literal fibers
\((\sigma,e,\ell,\ell')\), each costing exactly \(2^q/2^{n'}\)
products because the type map is onto. Different tiles may
pay duplicated physical products; the stated count is an upper
bound, not dependent on cross-tile memoization.

Choose the binary linear code systematically: first d columns
identity, other columns independent uniform forms for the
expectation argument. The contribution for nonzero basis vector z
is at most \(2^{\mathrm{wt}(z)}2^{-\mathrm{wt}(\mathrm{code}(z))}\).
The systematic part cancels, and the expectation of the sum is
\((2^d-1)(3/4)^{n'-d}\), so select a code attaining at most this
value. For \(w\le2^{.04n'}\) the bank ratio is at most
\[
 w^2(2^d-1)(3/4)^{n'-d}
 \le 2^{-(.0661\ldots)n'},
\]
and the shared ratio is \(O(2^{-.055n'})\). This bills all
nonprivate paired products and gives \(O(2^{q-.05n'})\) for
both together. The equality computation per output comprises its
own unique private value and the fixed shared/bank decoding rows.
No full product is done in a scalar linear map.

There are two fixed pregate matrices (input label widths
\(2^{\dim A+\dim C}w\) and \(2^{\dim X+\dim C}w\)),
and one fixed nonprivate decoder of inner width
\(O(2^{q-.05n'})\). Their output row widths are at most a
constant times \(2^q\); in each case batch all I tile columns.
For a rectangle with output logs \(q,3m-q\), the exact thin
cutoff in log width is \(q-q^2/(3m)\), by
[Uznański's primary thin Work theorem and universal integral
transfer](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex)
(appendices on work and biadditive products). Here
\[
   q^2/(3m)\le 820^2\,(2.1/F)g/3 < .00471g,
   \qquad .05 n'\ge .014g
\]
for large g. The input gaps before the same cutoff are at least
\(\min(\dim A,\dim X)-\log_2 w>100g\). Usual constant-factor
row rounding and the factor in the decoder width leave strict
fixed gaps normalized by m. **Both aspect exponents and the
normalized gaps are bounded away from zero by fixed constants**:
\(g/m\in[1/F,2.1/F]\), and \(q/g\) stays in a fixed positive
interval. Thus the primary uniform compact-aspect theorem
genuinely has an m-independent work constant here, unlike the
earlier quadratic-height function-CRT idea.
All these multiplications have one fixed integer coefficient
matrix, so they act as linear maps over the additive group of
any data ring, not as additional paired data products.
Total cost is three \(O(2^q I)=O(Q^3)\) calls plus the billed
products and one private-value correction per output.
Since \(.04 n'\ge .011g\) and \(.05n'\ge .014g\), both
the displayed polynomial width and surplus claims follow
from \(g\ge m/F\).

## 5. Prior attempts, limits and finite replay

A proper actual subfield can give such batching on divisible
degrees, but the divisor tile does not require any subfield
or any constant extension inside the data ring. The earlier
asymmetric chart permits all m but requires a final group
transform across native outputs, costing polylogarithmic
overhead. This construction is a different geometric
partition into literal bilinear tiles, not a substitution
of smaller dense output rectangles (the physical affine graph
has no 4-cycle). Standard selected-entry algorithms place
a different bound on dense-call subsets and do not supply
this identical function-field template or its leading
one product per physical edge. The thin compiler itself is
explicitly taken from the cited prior source. This note does
not claim a wider single-shot exponent, full dense multiplication,
or a computationally efficient discovery of the fixed template.

The small replay uses binary projected inverse types represented by
\(1,z\), with reciprocal \(1,z^{-1}\), at a degree-two
role, then injects genuine non-subfield local divisor tiles into
a prime-degree label field. It checks ordered products, all packet
and bank addresses, and physical incidence replay. It is a replay
of the local identities, not of asymptotic existence of the tower
role supplies, which is proven analytically in §§1–2.
