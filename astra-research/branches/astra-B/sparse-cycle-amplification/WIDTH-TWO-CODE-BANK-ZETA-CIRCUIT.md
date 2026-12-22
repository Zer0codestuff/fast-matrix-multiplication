# A fast exact decoder for the width-two code bank

This combines the width-two k+1 private matching tape with C893's
weighted binary code bank. It gives, for every associative unital
data ring and for all outer sizes n, ordinary exact width-two
multiplication with
[
  n^2+O(n^{2-epsilon}) text{data products},qquad
  O(n^2log(2+n)) text{data additions/subtractions},
  qquad epsilon=	frac12log_2(4/3)approx0.20751875.
]
Only additions, subtractions and ordered ring products are used.
The decoder's scalar powers of two use repeated doubling, never
division. The better product exponent here is for width two
specifically, not C893's polynomial-width statement.

## 1. Product ledger using the enumerator, with direct bad types

For a grid of size (N_0=2^L), choose the C893 deterministic
binary code (Csubset mathbb F_2^L) of dimension
(d=lfloorepsilon L floor), rounding by at most one if using
that conservative code template. Its enumerator obeys
(Psi(C)=sum_{c
e0}2^{-mathrm{wt}(c)}=O(2^{d-c_0 L})),
(c_0=log_2(4/3)). The expectation proof of this bound does
not need the maximum-weight restriction here: just minimize
the conditional expectation of W in C893 §2; its final value
<1 gives full code rank. Set (S={t:exists c
e0, tmathbin{&}c=0})
as before, (|S|/N_0≤Psi(C)). For (t
otin S), use the injective
subgroup (tmathbin{&}C) and match each coset by t. All crossings
fall in S. For (t∈S) use the ordinary dot product at all (N_0)
outputs of that t; the number of such product gates is at most
(2N_0|S|). No frozen-coordinate subgroup is needed. The bank
charges (2N_0|S|) too. Overall (r=N_0^2+O(N_0^{2-epsilon}))
since (k=2^d), so 1/k and (Psi(C)) are both O(N_0^{-ε}).
The k+1 formula and all shared correction coefficients are exact.

## 2. Decoder by adjoint AND-convolution

Index addresses by subsets of ({1,ldots,L}) (binary vectors).
Write (bar c) for the subset complement of a codeword. Fix a row
label a. Define a data-ring array F_a supported on S by
(F_a(s)=H_0(a,a+s)) at each allowable bank pair, and 0 otherwise;
here + on labels is XOR. Analogously for fixed column label b set
(F^b(s)=H_1(b+s,b)). For a good output (a,b=a+t), its two
correction sums in the exact tape are
[
  sum_{c∈Csetminus0}F_a(tcapbar c),qquad
  sum_{c∈Csetminus0}F^b(tcapbar c).
]
Indeed the other matching positions are (a+(tmathbin{&}c));
their cross-pair difference with a or b is
(t+(tmathbin{&}c)=tcapbar c). Distinct codewords have
distinct image because t is good. Since (F(t)=0) at good t,
we may include c=0. Thus the same linear map (mathcal TF(t)
=sum_{c∈C}F(tcapbar c)) computes either array in full; bad-type
results are unused.

Let (G(v)=1_{{v=bar ctext{ for some }c∈C}}), an integer
array, and let (A) map array X to its AND-convolution with G:
((AX)(u)=sum_{tcap v=u} X(t) G(v)).
The desired transform is its transpose (A^T).
The upper subset zeta operator (ZF(s)=sum_{tsupseteq s}F(t))
takes an AND-convolution to a pointwise product, so
[
  A=Z^{-1}operatorname{diag}(ZG)Z,qquad
  mathcal T=Z^Toperatorname{diag}(ZG)(Z^{-1})^T.
]
This holds over the integers and as a linear operator on ring
elements, using only distributivity. The transposed zeta and
Möbius transforms each use usual one-coordinate add/subtract
butterflies with (O(LN_0)) operations. Every diagonal coefficient is
((ZG)(s)=|{c∈C: ccap s=arnothing}|=2^{d-mathrm{rank}(M|_s)}),
where M generates C. These ranks are label calculations over F₂,
independent of input data. The integer scaling requires ≤d
doublings of one ring element, so the complete decoder takes
(O(LN_0^2)) additions, running it for all rows and columns.
Base sums and all private bilinear inputs take O(N_0²) additions
by reusing the two sums in each coset; direct bad outputs take
O(N_0²). No commutative scalar parameters are needed at evaluation.

## 3. Arbitrary n without degrading the product exponent

Write n as a sum of distinct powers of 2, and use these block sizes
on each of the two outer axes. A pair of blocks of sizes b_i,b_j
is tiled into (max(b_i,b_j)/min(b_i,b_j)) squares of side
(min(b_i,b_j)), an integer exactly because sizes are dyadic.
No accumulation between such outputs is needed: all subblocks
solve the entire width two. Product overhead sums as
[
 sum_{i,j} O(max(b_i,b_j)min(b_i,b_j)^{1-epsilon})
       le 2n,O!left(sum_i b_i^{1-epsilon} right)
       =O(n^{2-epsilon}),
]
using geometric decay of distinct powers. Addition cost of every
tile is O(area · log(2+n)), hence O(n² log(2+n)) altogether.

## 4. Separate subpolynomial-width consequence

For a target width (w≤2^ell), pad only the channels to 2^ℓ.
Take the ℓ-fold Kronecker tensor product of the base
(N_0×2×N_0) circuit, which multiplies
(M=N_0^ell) by width (2^ell) by M with r^ℓ products.
For coefficient linear transforms one can evaluate the Kronecker
maps along their axes. On the input side the costs per factor
are (O(r^{i-1}(2N_0)^{ell-i} N_0^2)); on the output side
they are (O(r^{ell-i}N_0^{2(i-1)}N_0^2log(2+N_0))).
Since (r≥N_0²) by field flattening (or add virtual zero gates),
their sums are (O(ell r^elllog(2+N_0))). Composition uses
ordinary sums and products of integer coefficients in its
factored evaluation, not noncommuting products of data inputs.

For general n choose (N_0) a power of two with
(n^{kappa/ell}/2<N_0≤n^{kappa/ell}), where κ∈(0,1)
is fixed. Then (M≤n^kappa), zero-pad outer blocks of side M.
For every fixed (c<epsilon) choose κ with κε>c. Uniformly
for (ell≤clog n/loglog n),
(ell N_0^{-epsilon}=o(1)); the rank ratio
((1+O(N_0^{-epsilon}))^ell=1+o(1)). Also
(elllog N_0=O(log n)). Thus leading n² ordered products
and O(n² log n) additions hold throughout this subpolynomial
width range over any associative data ring. This does **not**
claim the same addition cost at C893's polynomial widths.
