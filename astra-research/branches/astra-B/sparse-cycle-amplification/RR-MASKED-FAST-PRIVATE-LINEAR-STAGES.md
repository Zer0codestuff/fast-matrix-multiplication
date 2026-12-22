# Near-linear private stages of the RR incidence circuit (partial)

For the bounded-integer modular product construction of
RR-COUPLED-BANK-EXACT-BOUNDED-INTEGER-MODULAR.md, all input forms
of both private tapes and of the literal bank, and the linear
private output routing **after correction of each gate**, can be
evaluated in \(O_C(Q^3\operatorname{polylog}Q)\) scalar additions
and fixed scalings. This is **not** a total-arithmetic result:
aggregating bank products into the corrected private gates is
still an unresolved part of the linear stage. The statement also
applies to a fixed data prime factor coprime to the affine
label prime. It does not claim an FFT with division by the label
prime on rings of that characteristic.

## 1. Fourier tools and parameters

The modular characteristic M in the bounded-integer circuit is
coprime to the affine label prime p=2 or 3 (take the cutoff r0>p).
Adjoin a formal primitive p-th root to the data coefficient
ring by the degree p−1 cyclotomic polynomial. This is a free
constant-rank module over the data coefficient ring. The
p-ary character orthogonality holds identically by the
cyclotomic relation, and division by powers of p uses units.
A radix-p additive DFT on the label field \(K=F_{p^m}\)
or any fixed Fp-subspace therefore uses \(O(N\log N)\) linear
scalar operations for a vector of length N, with constant
overhead to expand the root-of-unity scalars over the base
ring. The Fourier transform is always applied **linearly** to
data or already-computed products, not as additional ordered
data multiplications in that scalar extension. Poles and tape
coefficient zeros do not change this argument.

Use \(\chi\) defined by the label field trace and this fixed root.
For each data lane precompute Fourier transforms of all original
rows in their intercept b coordinate, and all input columns in
their ordinate y coordinate. These cost \(O(Q^2 w\log Q)\)
linear operations. Separately precompute for each physical row
and column the literal lane arrays at each relative gate label u,
\(\le q\) per class in the auxiliary trace field of size q.
This costs \(O(Q^2 wq\,\#\mathrm{classes})\) additions and fixed
scalings and covers all bank factors as lookups.

Recall the projected type \(\pi(x)-\pi(a)\in M_{\mathrm{types}}\)
and the additive matching subspace of slope and abscissa
directions \((sv,s^{-1}v)\) indexed by \(v\in V\).
Write \(k=|V|\). For the binary/ternary constants of that
construction, \(\log_Q |M_{\mathrm{types}}|\le.116\), and
\(\log_Q(k wq)\) is much less than .05 for all large Q.
Indeed the binary type map has \(4n\le .08m\) coordinates as
Fp dimensions, and the ternary type map \(12n\le24m/208\).
The auxiliary q is at most \(k^{1+\varepsilon}\) for fixed small
\(\varepsilon\), and neither w nor k can approach even \(Q^{.01}\).
Polylogarithmic class factors therefore leave large room in the
precomputation ledger below.

## 2. A factors by an intercept FFT plus a small vertical FFT

For a fixed projected type t direction s, pick a representative
a0 of a slope coset modulo sV. All possible quotient coset
representatives with first coefficient a0 are
\((a_0,x_0)\) with \(\pi(x_0)=t+\pi(a_0)\). For each v∈V the
row is indexed by \(a=a_0+sv\), \(b=\beta-sx_0v+h(v)\), where
\(h(v)=g(v)\) in the binary polar chart and \(h(v)=-v^2/2\)
in the ternary symmetric chart (with a suitable intercept β
origin). For an arbitrary selected tape/class/evaluation point
z, write the prescribed A-coefficient vector on lanes at v as
\(f^A_{z,\ell}(v)\), including its class and target filter.
It depends on v,z but not on data or β,x0. The contribution at
a Fourier frequency \(\omega\) of β is, up to the conventional
choice of positive or negative transform sign,
\[
 \sum_{v\in V}\chi(-\omega s x_0v)\,
      \chi(\omega h(v))\sum_{\ell=1}^w
                        f^A_{z,\ell}(v)\widehat A_{a_0+sv,\ell}(\omega).
\]
For each t,a0,z,ω, build the vector of the last two factors
indexed by v and take its additive Fourier transform on V.
Then each x0 just chooses one Fourier index, the restriction
\(v\mapsto\chi(-\omega s x_0v)\). This index is computed as
label setup, not an operation on data values. Inverse DFT in
β for every actual quotient-coset gate gives all required A
factors. The precomputation can harmlessly scan all q
evaluation points (and class/tape indices), but the inverse
DFTs are only done for the \(k+O(D\#\mathrm{classes})\) actual
gate points of the two helper tapes on all accepted classes.
Their total β-expanded length is \(O(Q^3)\).

## 3. B factors with reparameterized representatives

For B choose once a representative \(x_*\) of each physical
x-coset modulo \(s^{-1}V\). For any old representative x0 of
a quotient coset, there is a unique \(e\in V\) with
\(x_*=x_0+s^{-1}e\). Set \(a_*=a_0+se,\ v'=v-e\); then the same
coset is parameterized by \((a_*,x_*)\) and v'. Its ordinate is
\[
 y=\beta_B+(a_*/s)v'+h_e(v'),\quad
 \beta_B=\beta+a_0x_0+(a_0/s)e,\quad
 h_e(v')=-e v'+(v'+e)^2+h(v'+e).
\]
This follows directly from \(y=ax+b\) and the A intercept law,
and is valid even for the binary polar \(h(v)\), without
presuming that changing representatives only shifts β.
The B factor uses the old v-index \(v'+e\); in particular its
relative trace label and sub-tape inclusion tests are still
in the originally chosen class, not recomputed on v'.
Precompute the same Fourier tables for all e∈V, each x*
coset, z,ω,t and class/tape, shifting the coefficient vector
accordingly. Then varying \(a_*\) just selects a character
of V determined by \(a_*/s\), and the inverse DFT parameter
\(\beta_B\) determines the intended β by one label translation.
This permits even the mixed-prime arbitrary injective pieces
without assuming they commute with the shift e.

Summing the A precomputations costs
\(O(|M_{\mathrm{types}}|Q^2q(w+\log k)\,\#\mathrm{classes})\)
linear operations: there are Q/k slope cosets per t, q gate
labels and Q frequencies, and O(k(w+log k)) work per vector.
The corresponding B cost is at most k times this, due to the
e enumeration. Both are \(o(Q^3)\) up to polylog factors by the
fixed numeric slack in §1. The actual inverse DFTs for both
legs use \(O(Q^3\log Q)\), as each family follows its ordered
matching parameter β one-to-one.

## 4. Corrected private routing, not bank accumulation

Once each private gate datum has its summed crossing error
removed, the two helper interpolators can be implemented in
quasilinear time per original matching by the geometric helper
sets of TRACE-LANE-FAST-PRIVATE-LINEAR-STAGES.md §3.
Its sparse monomial system has a transposed Vandermonde
evaluation at consecutive powers of one field generator.
Transforming helper values and evaluating the sparse
interpolating polynomial on all gates uses only precomputed
scalar multiplication, linear finite-field polynomial
arithmetic and a final coefficient trace. Over each data prime
component hardwire these field scalings as linear maps in a
prime basis. If the coefficient arrays of the private gates
were CRT-combined to work over the modulus, the *linear*
routing can use separate component modules and CRT at the end,
a factor polynomial in log Q (the number of data primes and
their auxiliary field degrees are both polylogarithmic). This
does not multiply any already-computed paired data values.
Full-grid scalar routing per class costs
\(O(q\operatorname{polylog}q)\) linear operations via the
transposed Vandermonde/rational evaluation method, even if
only a subset of nodes is used for actual products. In the
current modular proof \(q/k\) and the number of classes are
polylogarithmic, so this still totals
\(O(Q^3\operatorname{polylog}Q)\). Sparse multipoint
evaluation at a special matching subset of nodes is not needed.
For the actual product gates combine the component input
factor values by CRT and perform **one** multiplication modulo
M per padded gate position; use component linear processing
only before or after products. Executing each component product
separately would instead multiply the product count by the
number of CRT primes.

The unresolved bank routing is not the transform in this
section. For one concrete bank pair, its candidate original
types have free coordinates precisely on the zero roles of its
relative codeword. The corresponding selected direction s_t
can depend arbitrarily on these free coordinates, and physical
correction routing also involves the matching coset and
decoder. Counting the few distinct paid bank products does not
automatically give an equally small sum of linear uses.

## 5. Exact finite replay

`python3 replay_rr_masked_private_fourier.py` independently compares
literal factors, fully summed forward Fourier tables with character
restriction/lookup, and β inversion. It passes 2,048 A/B factor
checks over the binary F16 geometry and 1,152 over the ternary F9
geometry, with input data in Z/35 and nonconstant test masks and
shifts. This is a finite check of the two input legs, not of the
asymptotic runtime, helper interpolation, or bank routing. Exact
counts are in `RR-MASKED-FAST-PRIVATE-LINEAR-STAGES-REPLAY.json`.
