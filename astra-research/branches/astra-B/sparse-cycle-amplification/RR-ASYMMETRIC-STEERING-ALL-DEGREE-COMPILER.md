# All-degree simultaneous polynomial width and near-linear exact work: asymmetric steering charts

**Candidate theorem for independent audit.** Let the label field be
\(K=\mathbb F_Q\), \(Q=p^m\) with \(p=2\) or \(3\).
For every sufficiently large m, on the **literal** affine-incidence mask
\(y=ax+b\) with independent inputs at all \(Q^2\) lines and \(Q^2\) points,
there is an exact circuit over every associative unital data ring.
Uniformly for \(1\le w\le Q^{1/70000}\) when \(p=2\) and
\(w\le Q^{1/100000}\) when \(p=3\), it uses
\[
  Q^3+O(Q^{3-1/50000}) \text{ ordered paired data products},\qquad
  O\big(Q^3(\log Q)^2(\log\log Q)^2\big) \text{ total scalar operations}.
\]
Fixed integer scalings are unit-cost scalar operations, not paired data
products. No ring commutativity, division, approximation, dense product
claim, label subfield, format padding, coefficient bit-cost or fast setup
assumption. The earlier subfield batch has strictly O(output) operations
for an infinite divisibility subfamily; this note attains near-linear
operations for **every** degree, including prime degrees. Width one uses
the ordinary outer-product gate at each requested position.

## 1. Restrict only the smaller steering leg

Use the audited ordinary-divisor RR setup and role supplies of
[RR ordinary setup](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md) §§1–2.
For a fixed constant F below choose the first genus \(g\ge m/F\), and
take \(n=\lfloor b_0m/F\rfloor\) places, total degree
\(G=\kappa n\). Here \(\kappa=4,b_0=.74,g\le2.02m/F\) in
the binary case, and \(\kappa=6,b_0=4.3,g\le3.03m/F\)
in the ternary case. There is one degree-m evaluation place E where
\(L(C)\) injects, \(C=(m+g-1-h)P_\infty\), \(h=O(\log m)\).
The ordinary nonspecial choice B has degree \(G+g-1\) and its
role evaluation is an isomorphism. The large steering divisor
\(A_s=C-B\) has disjoint support from E and the roles; evaluation to
roles is onto. As before all spaces below use their image at E in K.
There is an onto type map \(\pi:K\to M\), \(|M|=p^G\),
from the role coordinates extended off \(L(C)\). In ternary split
each role residue into two 3-dimensional blocks; in binary use all four
dimensions. The same fibre prescription \(f_t\) for each side gives
\[
  \pi(sv)=\pi(rv),\qquad
  t+\pi(r\lambda)\ \text{has the designated zero block at each
  nonzero code coordinate of }\lambda.
\]
Only the product rule from \(L(A_s)L(B)\subset L(C)\) is used.

The large fibre \(S_t\) is the inverse image of \(f_t\) in
\(L(A_s)\), with zero discarded. Its common affine codimension in K
(before discarding zero) is \(c_s=2G+g+h-1\).
Set \(d_R=2c_s+\lceil m/F\rceil\).
Choose \(A_r=A_s-zP_\infty\) of degree \(d_R+G+g-1\)
so \(z\ge0\), possible since \(d_R+G+g-1\ll \deg A_s\)
in the parameters below. Even after subtracting the role divisor its
degree exceeds \(2g-2\). Thus the fibre \(R_t\) of \(f_t\) in
\(L(A_r)\) has exactly \(p^{d_R}\) elements before discarding zero.
Injectivity at E follows from \(L(A_r)\subset L(A_s)\). In this way
only the **right** steering direction \(r\) is constrained to be small.

For a uniform \(U\in K^\times\), let \(D(U)\) count pairs
\((s,r)\in S_t\times R_t\) with \(sr=U\). Write \(L=Q-1\) and
\(N_S=|S_t|,N_R=|R_t|\). The nontrivial multiplicative
character sums of \(S_t\) are bounded by \(\sqrt Q\)
(by the affine-subspace Gauss argument of
[the original palette](RR-PRODUCT-PALETTE-AND-PACKED-ROLES.md) §1).
No character bound on the smaller side is assumed. By multiplicative
Parseval on \(R_t\),
\[
 {\mathbb E}D=N_S N_R/L,\qquad
 {\rm Var}\,D\le QN_R/L,\qquad
 \Pr[D=0]\le QL/(N_S^2N_R)=O(p^{-\lceil m/F\rceil}).
\]
The bound is uniform even at the zero-residue type. A constant number
of uniform products, e.g. \(3F\), hits every \(t\) by a union bound
over at most Q types. One may instead choose greedily the product
hitting the most remaining types. For a fixed t choose
\(s_t,r_t\) and \(U_t=s_t r_t\) from this one shared palette
before seeing data.

Lift the linear label code \(V\) of even dimension d into \(L(B)\)
as in [the coupled bank](RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md)
§§1–4. In particular select its audited binary systematic weight
enumerator or the ternary unrestricted weight enumerator. Crucially
all right shifts \(r_t v\) lie in the same additive subspace
\[
 X=L(A_r+B)(E)\subset K,\qquad
 \dim X=d_R+2G+g-1.
\]
This follows from actual product of functions, not a dimension bound
on an arbitrary set of field products. The equality is by \(A_r+B
\le C\), evaluation injection and ordinary Riemann–Roch in high
degree. There is no assumption that \(s_t V\subset X\), nor that
\(X\) is a subfield. The dimensions are uniform in the chosen types.

## 2. Bijections and the exact fixed convolution kernels

Let \(x_0\) range over any representatives of \(K/X\).
For the physical coordinates normalize
\[
 x=x_0+x_1,\quad a=x_0+\alpha,\quad b'=b+a x_0,
 \qquad x_1\in X,\quad t=\pi(x_1)-\pi(\alpha).
\]
For each t fix a representative \(x_c\) of each coset of
\(r_t V\) in \(X\). An output packet centered at
\((\alpha_c,x_c,b'_c)\) has its outputs at
\[
 \alpha_v=\alpha_c+s_t v,\quad x_{1,v}=x_c+r_t v,\quad
 b'_v=b'_c-s_t x_c v+U_t h(v), \qquad v\in V ,
\]
where \(h(v)=-v^2/2\) in odd label characteristic and is the
binary polar quadratic in the ordered code basis otherwise.
The physical ordinate at a requested output is still \(y=ax+b\).
Every output uniquely finds its packet: \(x_0\) from x,
then t from the projected difference, \(x_c\) from \(x_1\), v from
\(x_1-x_c=r_t v\), then the two center coordinates by undoing the
displayed translations. Every v preserves t by the RR product rule.
Physical row and column assignments are each injective because
\(s_t,r_t\ne0\). In binary one uses the designated center, not
an assumption that arbitrarily reanchoring the polar chart is a group
action.

For any width w use [C892](../../astra-C/C-FMM-892-polynomial-thin-leading-one.md)
§1 with an additive identification of V with pairs over a field of
size \(\sqrt{k}\), \(k=p^d\), and w−1 distinct evaluations.
Its private form coefficients at v depend only on the relative index
in this fixed labeling, and its shared form coefficients depend only
on the lane and its evaluation label. At selected output v use the
\(w-1\) matching shared values minus its own unique private value.
All spurious monomials have distinct row and column indices in the
packet and can be subtracted via a literal paid bank product.

For an ordered crossing from index u on the line side to index z
on the point side, record the physical bank pair by
\((\alpha_u,x_{1,z},b'_u;e)\), where \(e=y_z-a_u x_z-b_u\).
Then its type is \(\sigma=t+\pi(r_t(z-u))\), and its offset
is the earlier coupled value
\[
 e=U_t[(z-u)z+h(z)-h(u)].
\]
It is \(\tfrac12 U_t(z-u)^2\) in ternary and has at most
\(2^{\mathrm{wt}(\lambda)}\) possibilities for each nonzero binary
basis-index of \(z-u\) and U. The actual bank is a type/offset/lane
**superset** that includes entire fibres for each admitted species.
Each of its species contains exactly \(Q^3/|M|\) products; separately
read both ordered forms as physical inputs. Its masks do not depend
on the coset representative \(x_0\).

Fix a linear section \(j:M\to K\) of \(\pi\), \(T=\ker\pi\).
For every bank entry and every physical output of type t and local
location \(x_1\), write \(\alpha=j(\pi(x_1)-t)+H\), \(H\in T\).
In the bank entry use the analogous normalization with its own
type \(\sigma\). Fix the local output row \((t,x_1)\). Its own
index v and center \(x_c\) are determined by that row. In a crossing
to \((\sigma,e,\ell,\ell',x_{1,z})\), the changes from the current
\((H,b')\) to the bank's coordinates are precisely
\[
 \Delta H=s_t(u-v)+j(\pi(x_1)-t)-j(\pi(x_{1,z})-\sigma)\in T,
 \quad
 \Delta b'=-s_t x_c(u-v)+U_t(h(u)-h(v)).
\]
Both are independent of \(H,b',x_0\). This proves the literal
bank correction is a matrix of **fixed convolutions** on the
elementary group \(\mathcal H=T\times(K,+)\), evaluated on
\(Q/|X|\) columns (the different \(x_0\)'s). Encoding the shifts
with minus their argument implements \(F(H+\Delta H,b'+\Delta b')\)
by usual group algebra multiplication. This step keeps mixed-lane
terms, not only the two anchored channels of the older width-two
compiler. All bank values themselves were evaluated once and are
merely reindexed into these arrays.

## 3. Pregates and shared gates must also be charged

Compile private **and** shared factors by the same method. For the
private form rows use \((t,x_1)\) as in §2. For shared form rows use
\((t,x_c,\ell,e_\ell)\) at the canonical center, where \(x_c\)
runs through the \(|X|/k\) representatives at t, \(\ell<w\), and
\(e_\ell\) is its desired value in the field of size \(\sqrt{k}\).
These add at most \(|M||X|(w-1)/\sqrt{k}\) rows, and each actual
shared product appears once. For a shared row set v=0 below.

For the A-input, supply arrays indexed by \((\mu,\ell)\);
at \(H,b'\) and column \(x_0\) read the physical lane at
\[
 a=x_0+j(\mu)+H,\qquad b=b'-a x_0.
\]
A term at u in a pregate chooses \(\mu=\pi(\alpha_u)\);
its H and \(b'\) shifts are exactly those in §2 with
\(j(\pi(x_{1,z})-\sigma)\) replaced by \(j(\mu)\).
They depend only on template indices. There are \(|M|w\)
inner array labels.

For the B-input supply arrays indexed by \((x_{1,u},\ell)\);
at \(H,\beta\) and column \(x_0\) read the physical lane
\[
 x=x_0+x_{1,u},\qquad y=\beta+(x_0+H)x_{1,u}.
\]
The H here is the **output** H and is unchanged. At u in a pregate
one must read \(y_u=b'_u+(x_0+\alpha_u)x_{1,u}\), so take
\[
 \beta=b'+\Delta b'
  + \big(j(\pi(x_1)-t)+s_t(u-v)\big)x_{1,u}
\]
with \(\Delta b'\) from §2. This also is a fixed convolution shift,
now only in the second coordinate. There are \(|X|w\) inner labels.
All array entries are copies of raw inputs, including repetitions
in H; their total cannot exceed the eventual scalar-work bound:
the two inner dimensions have the same strict thin gap computed below.
Bank factors are literal lookups with no input linear work.

The shared **output** correction can be routed separately in
O(\(Q^3\)) arithmetic without enumerating every use: for each
matching the same fixed \(k\times(w-1)\sqrt{k}\) zero-one matrix
maps its paid shared values to their sum at each output. Stack all
\(Q^3/k\) matching columns. The outer exponents in base Q are
\(a=d/m\), \(b=3-d/m\); the inner exponent is \(\alpha_w+d/(2m)\),
where \(w\le Q^{\alpha_w}\). It is below \(ab/(a+b)\) with
strict fixed gap at the parameters below. Thus this is a single
thin linear matrix call. The private value needs one own-output
subtraction.

## 4. Ledger, exact ring scope, and strict room

Write \(\theta=G/m\), \(\xi=\dim X/m\).
All three chart convolutions have outer exponents
\(a=\theta+\xi\), \(b=1-\xi\), up to constant factors in row counts.
For bank decoding the inner exponent is at most
\(\theta+\xi-\eta_B\), from its \(Q^{3-\eta_B}\) total paid
gates divided by fibre size \(Q^3/|M|\) and replicated labels
over \(X\). Its exact cutoff gap is thus positive when
\[
 \eta_B>(\theta+\xi)^2/(1+\theta).
\]
For the A and B input factors the inner exponents are
\(\theta+\alpha_w\) and \(\xi+\alpha_w\), respectively.
Both are below the same cutoff for the parameters given here, even
if the actual \(\xi\) is smaller than its stated upper bound.

- **Binary:** \(F=4000\), \(d=.437n+O(1)\), \(\alpha_w=1/70000\).
  The certified coupled enumerator gives
  \(\eta_B=[\log_2(32/17)-.437(\log_2(32/17)+\log_2(9/8))]
  (.74/4000)-2\alpha_w>.0000527\).
  Here \(\theta\le.00074\), and
  \(\xi\le(24(.74)+3(2.02)+1)/4000+o(1)=.006205+o(1)\).
  The cutoff loss is \(<.0000483\), and the shared saving
  \(d/(2m)-\alpha_w>.000026\).
- **Ternary:** \(F=30000\), \(d=.466n+O(1)\),
  \(\alpha_w=1/100000\). The enumerator gives
  \(\eta_B=(\log_3(81/29)-.466)(4.3/30000)-2\alpha_w>.0000472\).
  Here \(\theta\le.00086\), and
  \(\xi\le(36(4.3)+3(3.03)+1)/30000+o(1)=.00549634+o(1)\).
  The cutoff loss is \(<.0000405\), and the shared saving
  \(d/(2m)-\alpha_w>.000023\).

In both cases \(\xi\ge6\theta+o(1)\) from the RR degrees; since
\(\theta\) tends to the stated positive value, the other two thin
gaps follow from \(\xi-\alpha_w\) and \(\theta-\alpha_w\)
respectively exceeding the cutoff loss. Likewise
\(d/(2m)-\alpha_w>(d/m)^2/3\), the required shared-output
gap. The total ordered data products are exactly one private per
physical output, plus \(Q^3(w-1)/\sqrt{k}\) shared and the literal
bank upper inventory just charged: this yields the stated surplus.
All logs/constants/finite rounding are absorbed by strict slack.
The rectangular thin theorem is applied on a small compact
neighborhood of these exponents, using the explicit uniformity on
compact aspect intervals of the cited primary Work-below-threshold theorem
(pad only constant factors to round exact matrix formats).

Invoke the already audited [C948](../../astra-C/C-FMM-948-all-ring-cyclic-linear-deformation-compiler.md)
on \(\mathcal H\) for the three chart convolutions. Each of its
matrix multiplications has one fixed central side. There are
\(|\mathcal H|=Q^2/|M|\) group coordinates and \(\dim\mathcal H=O(\log Q)\);
each matrix output count times group size is bounded by
\[
 (|M||X|)\,(Q/|X|)\,(Q^2/|M|)=Q^3.
\]
Its division-free scaling and coprime recovery preserve the original
operand order, may be applied before or after actual product gates,
and need not work over an extension of the data ring at product gates.
This proves the claimed total arithmetic. The thin subroutines
are [Uznański's primary theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex),
appendix thin work/circuit and universal integral transfer, not a new
dense algorithm.

## 5. Prior derivation attempts and replay

The all-degree RR rank proof by itself leaves direct bank aggregation
superlinear (already cancellation-free obstructed in C936), and C948
by itself previously only accelerated width2's two physically anchored
channels. The subfield argument uses invariant smaller fields, so no
nontrivial m-divisor means no such partition at polynomial local width.
The asymmetric small **one-side shift span** above instead quantifies
the loss of thinness, without requiring the full chart group to commute
or replacing the affine operator by complete dense rectangles.
In particular the literal physical graph is C4-free at every m;
the easy vector/power rectangle prior in C933 changes the operator
and does not derive this statement. The direct substitution into
Alman–Vassilevska Williams and Karingula–Lovett selected entry
bounds is as in the
[subfield comparison](RR-SUBFIELD-BATCHED-POLYWIDTH.md) §4
and does not supply the simultaneous leading ordered-product
coefficient and near-output all-ring work. These are attempts to match
specific prior guarantees, not an absolute first-proof claim.


Run `python3 replay_rr_asymmetric_steering_all_degree.py`.
The same symbolic convolution templates are reused across every
abscissa coset in GF(16) and GF(27), with distinct steering ratios,
width 3, and ordered data in \(M_2(\mathbb Z/10)\) and
\(M_2(\mathbb Z/15)\), respectively. The fixtures intentionally include
a nonunit label prime. All 23,779 physical outputs, 490,370 charged
A/B term locations, and 513,352 mixed/anchored bank-use locations
match exactly. Dropping the chirp correction changes 222,240
physical lookup locations in this replay. The finite fixtures
test both polar and symmetric charts, not large-m RR exponent choices,
C948's already-audited arithmetic implementation, or small-size
product-count superiority.

