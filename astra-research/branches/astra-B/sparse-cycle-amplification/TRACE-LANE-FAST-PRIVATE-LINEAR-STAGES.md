# Near-linear private stages of the binary trace-lane multiplication circuit

**Partial result.** For the trace-lane leading-one dense circuit up to
\(\alpha<\tfrac12\log_2(4/3)\), all ordered-product input factors and
private output routing (once each gate's crossing corrections have been
subtracted) can be computed with \(O_\alpha(N^2\operatorname{polylog}N)\)
data additions/subtractions over any associative ring of characteristic
two. The cost of **summing the shared bank products into the corrected
private gates is not included**. This does not yet prove a quadratic
total-arithmetic bound at polynomial widths. The bilinear product-count
result in TRACE-LANE-FIXED-BINARY-LEADING-ONE.md is unchanged.

## 1. Good differences partition into pivot subcubes

Let the outer grid be \(\mathbb F_2^L\), \(N_0=2^L\), and let
\(C\le\mathbb F_2^L\) have dimension \(\ell\), \(q=2^\ell\), generator
column vectors \(g_0,\dots,g_{L-1}\in\mathbb F_2^\ell\). For good t
the vectors \(g_j\) with \(t_j=1\) span. Scan coordinates in order,
adding \(g_j\) when \(t_j=1\) and it increases rank. For a realized
pivot sequence P of size \(\ell\), every pivot bit is 1, every
nonpivot whose column was independent of preceding selected pivots
is 0, and all other bits are unrestricted. Hence the fibers of P
are literal disjoint subcubes, not just sets of bounded size. Columns
becoming dependent must be checked against **preceding**, not the
final, pivots. There are at most \(\binom L\ell\) sequences.

Within a fiber, the coordinate restriction \(C\to\mathbb F_2^P\)
is an isomorphism. Use as the reference of each coset of \(t\& C\)
its unique row with all P coordinates zero. The codeword label of
a physical row x is the unique \(c\in C\) with \(c|_P=x|_P\).
The label of a physical B-column y is similarly recovered from
\(y|_P+\mathbf1\), because the desired matched B-column for a row x
is x+t and all pivot bits of t are 1. Both label maps now depend
on the fiber only, not the values of any free t bits. Therefore
the target filters \(T_0=F_q\setminus S_0,T_1=S_0\) can be
applied to the physical row/column prior to processing t.

## 2. Simultaneous input factors on one subcube

Precompute all \(A_x(u), B_y(u)\) trace-lane forms for
\(x,y\in\mathbb F_2^L,u\in F_q\). This costs \(O(N_0qw)\)
data additions, including any forms used by bank products.
Use c interchangeably with label \(\iota(c)\) in those tables.
For fixed t, each gate of the first tape is indexed by a physical
row x', namely the member of its coset whose label is the gate
evaluation value. The second tape uses only gate rows with labels
in \(S_0\cup S_1\). The (filtered) A-factor is
\[
   \sum_{c\in C} A_{x'+t\&c}(\iota(c))\,
                 {\bf1}\{\operatorname{lab}_P(x'+t\&c)\in T_s\}.
\]
Indeed \(c\) is the relative codeword between target row and the
evaluation row. The B-factor is the same with the physical column
\(y=x'+t\&(c+\mathbf1)\) and the associated B-column label map.
This expression does not expand any data product.

For one fixed subcube, initialize the array of indices
\((x,c|_J)\), where J consists of free t coordinates and x has L
bits. Scatter the prefiltered \(N_0q\) entries to it after replacing
fixed physical coordinates \(x_j\) by \(x_j+t_jc_j\); for B, replace
c by its complement both in the fixed shifts and free index.
Scatter collisions are added. Along each free coordinate apply
the four-by-four integer matrix with row address (x',t) and
column address (x,c), entry
\[
                         {\bf1}\{x=x'+tc\}.
\]
This is a fixed constant-size butterfly. Its tensor product
returns all wanted sums on the subcube, with two terms per
local output, independent of how many original codewords share
the same restriction. An f-dimensional fiber costs
\(O(N_0q+fN_0 2^f)\) per leg/tape. The total is
\[
   O\big(N_0 qw+ N_0 q {\textstyle\binom L\ell}+ LN_0^2\big)
           =O(LN_0^2).
\]
Here \(q w\le q^2\), the fiber sizes sum to the number of good t,
and for all \(\ell/L\le c_0/2=0.20751875\dots\) one has
\(\ell/L+H_2(\ell/L)<1\) (upper endpoint <0.95). Bank factors
are lookups from the original \(A_x(u),B_y(u)\); bad differences
retain direct dot products with linear addition count bounded by
their subquadratic product count. Memory/sequential parallel
constants are not optimized.

## 3. Quasilinear corrected-gate decoding with geometric helper sets

Let \(D\) denote the exponent shadow of the trace-lane theorem and
\(d=|D|\). The d-dimensional space V of monomial evaluations has
exact dimension d, as all degrees are <q. Fix a primitive label
\(\zeta\in F_q^*\). Both helper sets may be chosen as consecutive
disjoint intervals of d powers of \(\zeta\), because
\(2d\le q-1\) eventually. This modifies the finite proof choice
of helper bases, not the labels, phases or crossing keys.

For an interval starting at h, let \(x_e=\zeta^e\). The observed
values of a polynomial supported on D are
\(m_i=\sum_{e\in D}v_e x_e^{h+i}\), \(0\le i<d\), so the linear
system is a transposed Vandermonde with nonzero distinct x_e.
An explicit fast solve puts \(P(z)=\prod_e(1-x_e z)\) and computes
\[
U(z)=P(z)\Big(\sum_{i<d}m_i z^i\Big)\bmod z^d,\qquad
v_e={U(x_e^{-1})\,x_e^{-h}\over\prod_{f\ne e}(1-x_f/x_e)}.
\]
To see this, the rational function \(U(z)/P(z)\) is
\(\sum_e v_e x_e^h/(1-x_e z)\); equality holds from the first d
coefficients and both numerators have degree <d. Evaluate at
the distinct roots after clearing denominators. The denominator
in the fixed scalar formula is nonzero and is a setup constant.

All polynomial operations depending on m can be implemented
using **only fast multiplication by precomputed polynomials**
and linear maps. For example, multipoint evaluation at the
nodes uses a fixed subproduct/remainder tree; Newton reciprocal
for each divisor is a constant independent of m. Use any
quasilinear field polynomial multiplication, e.g.
[Cantor–Kaltofen 1991](https://users.cs.duke.edu/~elk27/bibliography/91/CaKa91.pdf)
or [Gao–Mateer 2010](https://www.math.clemson.edu/~sgao/papers/GM10.pdf),
with one input fixed, which turns its bilinear scalar products
into scalar-linear operations. Evaluate the resulting sparsely
supported polynomial at the needed elements of \(F_q\) by the
same multipoint method, with total \(O(q\operatorname{polylog}q)\)
field-linear operations per group across the two tapes. Equivalently
one can run full-grid additive FFT after constructing the sparse
coefficient list. Take the linear trace of each decoder
coefficient, exactly as in the trace-lane theorem: after removal
of crossings, each gate datum already belongs to the data ring,
so one is simulating the scalar-linear operator over the central
field, not multiplying data in an extension. Encode each lifted
datum as an \(\ell\)-tuple, hardwire multiplication by fixed
\(F_q\) constants as binary linear maps, and apply componentwise
trace. Any auxiliary scalar extensions in a polynomial-multiplication
implementation similarly have \(O(\ell)\) degree using an additive
FFT of size \(O(q)\) in \(F_{q^2}\). The total remains
\(O(N_0^2\operatorname{polylog}N_0)\) ring additions. Both helper
sets use the same local gate factors, so the existing bank bound
continues to apply.

## 4. Unresolved crossing-routing problem

Before this decoder one needs crossing sum for each private gate,
not merely the sparse list of all paid bank products. In the
unfiltered tape let v=t\&(1+c), relative label u, and let x be the
physical row of a bank term. It contributes at (x',t) precisely if
\(x'=x+t\&\iota^{-1}(u)\) and \(v=t\&(1+c)\). At fixed bit j,
these conditions are a point in the two-bit cube (x',t) when
c_j=0, and an affine two-point subset when c_j=1. The target filters
must additionally be applied to x and x+v, using their two label
maps from §1; ignoring those tests overcounts. Per-key routing
fanout can be exponentially large, and a dense product transform
on four index legs is not \(O(N_0^2\operatorname{polylog}N_0)\).
This is a remaining step, not a tacit zero-cost use of the bank.
