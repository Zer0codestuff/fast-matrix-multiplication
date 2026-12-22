# Exact border complexity of private matching tapes, every width

**Theorem in the projected private model.** For k disjoint desired
diagonals of contracted width w, count ordered private products after
allowing arbitrary independently billed correction on crossed physical
positions. Assume only that the projected diagonal identity is regular
in a formal degeneration and specializes correctly. Then its **border
private count is exactly**
\[
                              k+w-1
\]
for every positive k,w and every data coefficient field. The upper is
an integral Laurent/rational coefficient identity, hence also valid as
a formal ordered degeneration over arbitrary associative unital rings.
The lower is a field statement. This generalizes the special
[width-three exact/border separation](MULTILANE-PRIVATE-BORDER-WIDTH3-SHARP.md).
It does **not** make crossed corrections free in a full multiplication
algorithm, establish an unrestricted/global rank, replace exact rank by
border rank, or give operational speed. For width 3 in characteristic
two, ordinary exact private count is \(k+\Theta(\sqrt k)\), while the
border count is \(k+2\).

## 1. Convex polynomial packing with only k+w−1 evaluations

Let positions be \(i=0,\ldots,k-1\), lanes
\(\ell=0,\ldots,w-1\), and \(\rho=k+w-1\). With central variables
\(t,z\), use the two polynomial encodings
\[
 A(z)=\sum_{i,\ell}t^{-i^2-2i\ell}A_{i\ell}z^{i+\ell},
 \qquad
 B(z)=\sum_{j,m}t^{2jm}B_{jm}z^{w-1-m}.
\]
Order matters only for the data factors, and all are A before B.
Let \(L>(k-1)^2+2(k-1)(w-1)\) be integral, and set
\(P(z)=\prod_{h=0}^{\rho-1}(z-t^{L+h})\).
Pay the \(\rho\) ordered products at the \(\rho\) distinct formal
evaluation points. Lagrange interpolation gives the unique remainder
\(C(z)=A(z)B(z)\bmod P(z)\) of z-degree less than \(\rho\).
The inverse Vandermonde coefficients exist over each Laurent field
and also formally over \(\mathbb Z((t))\): a node difference is a
power of t times a unit \(1-t^{h'-h}\) up to sign. No numerical
small real parameter is assumed and no divisor is applied to an
unknown data value.

To output a, use \(t^{a^2}[z^{a+w-1}]C(z)\) and specialize at
\(t=0\) **after** removing crossed monomials. Before remainder
reduction, a diagonal term (\(i=j\)) can have the selected
degree only when \(a=i+\ell-m\). Its exact t-exponent after
the output weighting is then
\[
 a^2-i^2-2i(\ell-m)=(a-i)^2.
\]
It is 0 precisely for \(a=i\) and \(\ell=m\), in which case
the ordered coefficient is \(+1\), and it is a strictly positive
integer otherwise. This squared shift is the entire unwrapped
diagonal cancellation; one does not approximate a matrix entry by
changing the bilinear operator.

Every lower coefficient of the monic P is divisible by \(t^L\).
Consequently for a monomial \(z^g\) with \(g\ge\rho\),
**each** coefficient of its remainder is divisible by \(t^L\):
replace \(z^\rho\) using the monic relation and induct on g.
The most negative single input-term t-exponent is at least
\(-(k-1)^2-2(k-1)(w-1)\); the second input and output scales
have nonnegative exponents. Thus wrapped terms all have
strictly positive final t-valuation, even for crossed terms.
The desired coefficient degrees never exceed \(\rho-1\).
Every actual diagonal coefficient is therefore regular with the
required limit, including any wrap.

If applying the formula to a literal mask, compute the bank of
ordered products \(A_{i\ell}B_{jm}\) for the crossing physical
positions \(i\ne j\) and subtract their exact Laurent coefficients
before specializing (or only their contributions to the
nonpositive orders). Those are still the same physical lane
products across different matching occurrences; parameter powers
are fixed routing weights. All off-position error corrections
are explicitly billed when quoting a global bound. There are no
unpaid cancellations between two varying product values.

## 2. Flat-span lower, identical for exact/approximate witnesses

Let \(\mathcal E=\bigoplus_i F I_w\) in
\(\bigoplus_i {\rm Mat}_w(F)\). A projected product gate is
an array of matrices with rank at most one in each block. Let
the span of the projected gate arrays over the Laurent field
have dimension s (≤r if r gates are paid), and take its flat
limit \(S_0\). Then \(S_0\) has dimension s and contains
\(\mathcal E\) because the regular approximate outputs have those
k independent specialized limits.

Choose any \(s-k+1\) independent projected gate arrays and
take the flat limit \(U_0\) of their span. Its dimension is
\(s-k+1\), it lies in \(S_0\), and every member has
each block rank at most \(s-k+1\), as minors vanish on the
generic span and on specialization. The formal fact about flat
limits follows directly by intersecting the Laurent vector
subspace with the power-series lattice (saturated direct
summand) and reducing a basis. Consequently
\(U_0\cap\mathcal E\ne0\); every nonzero vector in this
intersection has a block of rank w. Thus \(s-k+1\ge w\)
and \(r\ge k+w-1\). The lower concerns the projected model
even if an opponent mixes all output and helper values
arbitrarily. No constraint of having one designated gate per
output is used.

## 3. Prior and what does not transfer

[Bini–Lotti–Romani](https://doi.org/10.1137/0209053) and
[Schönhage](https://doi.org/10.1137/0210032) give the fundamental
approximation/interpolation tools; their partial matrix products
fix zero input coordinates or omit outputs, whereas this model
leaves arbitrary crossed monomials **inside** a target output
available for later correction. The valuation filter must be
checked after the diagonal projection, not presented as a
degeneration of the full unmasked operator with the same count.
The [Bläser–Ikenmeyer–Jindal–Lysikov completion-rank framework](https://eccc.weizmann.ac.il/report/2018/064/)
is a general way to phrase this projected model; the conclusion
here is the exact numerical count for this concrete mask and
target, not the discovery of that notion. Direct interpolation of
the t-parameter would pay for the growing exponent range, so no
leading-one exact rank consequence follows. The extraction of
z-coefficients by interpolation is classical polynomial
multiplication; the square-weight isolation and truncation
combine it with the lower for this mask.

As an example of a **fully billed**, still narrower global
consequence, use the audited ordinary RR palettes on the
literal affine mask and bank every permitted literal cross
lane monomial. Choose the systematic binary code rate .29
or unrestricted ternary .313 (even d, usual rounding). The
private relative excess is \((w-1)/p^d\), while the bank is
unchanged from the corresponding signed certificate:
\[
 \eta_{\rm priv}=d/m-\alpha,\quad
 \eta_{\rm bank}=\begin{cases}
 (\log_2(32/17)-.29(\log_2(32/17)+\log_2(9/8)))(.74/24.1)-2\alpha,\\
 (\log_3(81/29)-.313)(4.3/165)-2\alpha .
 \end{cases}
\]
Both gaps are positive for \(\alpha=1/115\) binary or \(1/125\)
ternary (minima >.00020 and >.00015 respectively; use any
fixed smaller saving, e.g. \(1/8000\)). Therefore the ordinary
affine **border** rank is at most \(Q^3+O(Q^{3-1/8000})\)
at these widths, over any coefficient field. This only improves
the prior arbitrary-field exact width guarantee; fixed positive
characteristic exact rank results may already permit wider lanes.
No total operations or exact affine claim.

## 4. Replay

Run `python3 replay_multilane_private_border_all_widths.py`. The finite checker
verified 681 surviving diagonal coefficients, 6,665 wrapped positive-valuation
diagonal terms, and 246,234 crossed coefficient addresses over GF(128),
F17 and F257. It independently applies evaluation, multiplies
a single ordered coefficient pair, interpolates the z-remainder and
compares with Euclidean reduction over small finite fields with
small nonzero t. It also checks the symbolic t-valuation of every
diagonal contraction including wrap cases. Numeric t checks are
only evaluations of the Laurent identities, not an approximation
error analysis or proof of the formal lower. No publication.

