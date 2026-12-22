# A fixed-binary quadratic-rank descent from C899

**Theorem.** For every fixed \(0<\alpha<\frac12\log_2(4/3)\) and
all integers \(1\le w\le N^\alpha\), ordinary dense
\((N\times w)(w\times N)\) has exact bilinear rank \(O_\alpha(N^2)\)
over \(\mathbb F_2\), consequently over any fixed characteristic-two
field. The binary-coefficient ordered circuit also works over any
associative unital ring of characteristic two. The lower bound
\(N^2\) by output flattening applies over fields. **This descent
does not preserve the leading constant 1**, which remains C899's
richer-field conclusion. It also does not make an all-arithmetic
time claim or a characteristic-zero claim. The proof assumes C899's
audited rich-field theorem.

## 1. Primary finite-extension fact and choice of dimensions

For each e, multiplication in \(\mathbb F_{2^e}\) has an
\(\mathbb F_2\)-bilinear algorithm of length \(\mu_2(e)=O(e)\),
with absolute constant. This is the bilinear (not total arithmetic)
extension-degree bound from Stéphane Ballet,
[Curves with Many Points and Multiplication Complexity in Any Extension of Fq](https://doi.org/10.1006/ffta.1999.0255),
Finite Fields and Their Applications 5(4), 1999. Its base-field
hypothesis is arbitrary prime power, so it includes F₂. The
constructive version is Ballet–Bonnecaze–Pacifico,
[Polynomial Constructions of Chudnovsky-type Algorithms for Multiplication in Finite Fields with Linear Bilinear Complexity](https://doi.org/10.1007/978-3-031-22944-2_3).
For an explicit field presentation an algorithm supplied in
another isomorphic presentation can be conjugated by
\(\mathbb F_2\)-linear isomorphisms; these cost no bilinear products.
Alternatively the rank bound alone suffices for the theorem.

Fix \(\alpha<\alpha_1<\frac12\log_2(4/3)\), and let
\(b=\lceil\sqrt{\log_2(2+N)}\rceil\), \(M=\lceil N/b\rceil\).
Use \(b\) blocks of size M on each *outer* axis, pad zero rows/cols
as needed, and keep the full width w in each block. Then
\(bM<N+b\); as \(w\le N^\alpha\), eventually \(w\le M^{\alpha_1}\)
uniformly in w. Indeed \(M\ge N/b\) and \(b^{\alpha_1}\)
grows only polylogarithmically against the strict power
\(N^{\alpha_1-\alpha}\).

Instantiate C899 at side M and width w using the fixed
\(\alpha_1\) parameters. Its required subfield is
\(\mathbb F_{2^\ell}\) for \(\ell=O_{\alpha_1}(\log M)\):
the dyadic grid side has log \(O(\log M)\), and \(\ell\) is
its code dimension. This is one field, common to all its
tile formulae, because its two helper bases were chosen in
the same evaluation field. For width 1 the theorem is trivial
and we need not invoke any positive \(\ell\). Set
\[
 e=\ell\lceil b^2/\ell\rceil,\qquad
 b^2\le e<b^2+\ell=O_\alpha(b^2).
\]
Then \(\ell\mid e\), so the rich coefficient field embeds into
\(E=\mathbb F_{2^e}\). Choose a generator \(\theta\) with minimal
polynomial degree e over F₂, hence \(\{1,\theta,\ldots,\theta^{e-1}\}\)
is a basis. Do not confuse this generator with the embedded
\(\mathbb F_{2^\ell}\) coefficient field's generator.

## 2. Simultaneous packing of all outer block pairs

Write \(A^{(r)}\) for the \(r\)-th M-by-w row block of padded A
and \(B^{(s)}\) for the \(s\)-th w-by-M column block of padded B,
with \(0\le r,s<b\). Define one rich-field product by
\[
  \widehat A=\sum_{r=0}^{b-1}\theta^r A^{(r)},\qquad
  \widehat B=\sum_{s=0}^{b-1}\theta^{b s} B^{(s)}.
\]
By distributivity its exact field output is
\[
  \widehat A\widehat B
   =\sum_{r,s=0}^{b-1}\theta^{r+b s} A^{(r)}B^{(s)} .
\]
Every exponent \(r+b s\) is distinct, the maximum is
\(b^2-1\le e-1\), and every physical block entry of \(A^{(r)}B^{(s)}\)
is an F₂ scalar. Consequently there is **no mod-polynomial
wrap** in the final packed answer. Taking the coefficient
at \(r+b s\) recovers block (r,s) exactly, with no accumulation
across blocks. Individual internal gate values of the rich circuit
do reduce modulo the extension polynomial as usual; this does
not alter the final equality, and the proof never tries to
read coefficients of its intermediates. Rich field constants
can be arbitrary elements of the embedded subfield; their
only effect in this descent is within linear maps or the stated
E gate products.

## 3. Product and linear costs; scope

Evaluate the C899 formula once at side M over E with the packed
inputs. Its cost is \(M^2+O_\alpha(M^{2-\eta_1})\) ordered E
products. Replace each E product by one \(\mathbb F_2\)-bilinear
multiplication tape of length \(\mu_2(e)\). All other operations
are F₂-linear: the input coefficient insertion, constants
multiplying data within E computation forms, interpolation
and output maps, and coefficient projection. They add no F₂
bilinear data products. This gives
\[
 (M^2+O_\alpha(M^{2-\eta_1}))\,\mu_2(e)
 =O_\alpha(e M^2)
 =O_\alpha((bM)^2)=O_\alpha(N^2).
\]
Thus the logarithmic extension cost is amortized across the
\(b^2\) simultaneous physical output blocks. Unbatched scalar
descent on a single outer matrix of side N would instead lose
a factor O(log N); the compensation here is the smaller outer
side M and the distinct coefficient recovery of all its b² blocks.
There is no claim to a leading 1 after the substitution: even
\(\mu_2(e)\)'s linear constant does not tend to one for full
field multiplication. No bound on *additions*, coefficient
map implementation time, or full-square exponent is inferred.
Above algorithm is constructive from the cited extension tapes
and C899 setup; if one cares only about a rank witness, \(\mu_2(e)\)
existence suffices.

The descended formula has binary coefficients, each product is
a linear form in original A data times a linear form in original
B data, always in order. Exactness over F₂ means equality of
ordered coefficients and so extends to any characteristic-two
associative unital ring, not only to commuting F₂-algebra inputs.
Equivalently the packed identity can be carried out in the
central scalar extension \(E\otimes_{\mathbb F_2}R\) and descended
coordinatewise, with the same ordered coefficient tensor.

This is a fixed-characteristic consequence, not the all-fields
claim. [Lee v2 §5](https://arxiv.org/html/2612.07975v2) has
quadratic-order rank over every field up to α<0.172… via a
different construction, and does not rely on this packing.
The claim here is an improved width exponent in characteristic two,
**quadratic order only** after fixed-field descent. A full
priority survey is outside this proof. A simple analogous transfer
also holds in other fixed positive characteristics whenever a
rich-family formula and a base multiplication theorem apply.

## Replay

Run from this directory:
    PYTHONDONTWRITEBYTECODE=1 python3 replay_fixed_binary_packing_descent.py

The replay checks two characteristic-two cases (b=2 with e=4,
b=3 with e=12), with padding on arbitrary outer side. It uses
a small complete C899 private+bank circuit over an embedded F16,
and independently replays coefficient packing and every decoded
dense output against direct binary multiplication. All field
products in this finite fixture are performed by an explicit
coefficient expansion whose ordering is checked. This fixture
uses schoolbook field arithmetic to verify the transfer, while
the asymptotic cost uses the primary linear bilinear theorem
above; no claim that the fixture itself achieves that cost.
