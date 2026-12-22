# Single-shot affine mask at polynomial width and output-linear total arithmetic

**Candidate theorem for independent audit.** Let \(q=2^m\) and
\(Q=q^{950}\). On the literal one-coordinate affine incidence
mask \(y=ax+b\) over labels \(\mathbb F_Q\), for all sufficiently
large m and uniformly for
\[
                        1\le w\le Q^{1/285000},
\]
there is an exact circuit over **every associative unital data
ring** with
\[
 Q^3\bigl(1+O(Q^{-1/288800})\bigr)
   \quad\text{ordered data-times-data products},\qquad
                   O(Q^3)\quad\text{total scalar operations}.
\]
Integer multiplication by a fixed scalar counts as one scalar
operation, not a paired data product. No variable operation on
labels, field inversion, interpolation, asymptotic approximation,
hardware timing, or bit-size bound is assumed. The construction
preselects its circuit and constants; general preprocessing time
is not part of the arithmetic bound. The stated family has label
degree a multiple of 950 and is infinite; it is **not** a claim
for every \(Q=2^m\). The field lower bound for the product count
remains the output flattening \(Q^3\).

This is polynomial width with polynomially decaying relative
excess and output-linear arithmetic simultaneously on a
one-shot \(C_4\)-free mask. The earlier polylog-width/small-surplus
observation is not the reason for the bound. The subfield
partition itself is already present in branch C's
[physical dense-call comparator](../../astra-C/C-FMM-935-sharp-single-shot-affine-dense-call-barrier.md).
The added step is to use each tile's **masked** tape, concatenate
its fixed linear maps over *all* tiles, and apply an asymmetric
dense routine only to multiplication by fixed coefficients.

## 1. Exact cut into copies of the smaller affine operator

Let \(K=\mathbb F_Q\), \(F=\mathbb F_q\subset K\).
Choose representatives \(a_0,x_0,\gamma\) of K/F (additive)
independently. For the tile \((a_0,x_0,\gamma)\), identify
the smaller physical coordinates \((\alpha,\beta)\) and
\((\xi,\upsilon)\), all in F, with
\[
 \begin{split}
  (a,b)&=(a_0+\alpha,\ \gamma+\beta-x_0\alpha),\\
  (x,y)&=(x_0+\xi,\ \gamma+\upsilon+a_0x_0+a_0\xi).
 \end{split}
\]
Direct expansion gives
\[
                        y-ax-b=\upsilon-\alpha\xi-\beta .
\]
The remaining coordinate label \(\gamma\) is uniquely the coset
representative of \(b+x_0(a-a_0)\), and a requested output
satisfies \(y-a_0x_0-a_0(x-x_0)\equiv\gamma\pmod F\).
Thus the \(I=(Q/q)^3=q^{3(950-1)}\) subfield tiles partition
the requested outputs exactly, each into a copy of the
**same** smaller affine graph with \(q^3\) incidences.
No tile is a complete allowed rectangle; it contains the
ordinary smaller \(C_4\)-free incidence mask. The input
copies across tiles are intentionally not identified when
evaluating the local tapes. In fact each physical row and
column occurs in exactly \(Q/q\) tiles, so forming all raw
batch-coordinate inputs costs \(2q^2 w I=O(Q^3)\) entries
(including redundancy), since \(w\le q^{1/300}<q\).

## 2. A template with one private product per output

Use the audited signature of the
[binary ordinary-divisor RR tape](RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md)
§2 for a small label q. It uses
\(n=\lfloor.74m/24.1\rfloor\) available degree-four places,
\(d=.437n+O(1)\) even, and a binary systematic generator
whose weighted bank after steering has the bound in
[the polar bank](RR-COUPLED-BANK-AND-BINARY-POLAR-INTERCEPT.md)
§§2–3. The degree and lift hypotheses are unchanged.
Use lanes \(w\le q^{1/300}\) (well below \(2^{d/2}\)).
The [signed multilane tape](../../astra-C/C-FMM-892-polynomial-thin-leading-one.md)
§1 uses exactly \(q^3\) private products in total, one
for each prescribed output. That private value enters
only its own output, with coefficient \(-1\). Its other
values are shared class gates and a bank of literal
ordered physical pair products; these are all on
fixed coefficient routing. The coefficient inventory
of the signed tape is \(0,\pm1\), in particular it uses
no label-ring scalars acting on the data variables.

The number R1 of all nonprivate gates is \(O(q^{3-\eta})\)
for \(\eta=1/304\). Explicitly the shared exponent saving is
\[
       .437(.74/24.1)/2 - 1/300
                  = .003375795\ldots > \eta ,
\]
and the signed coupled bank saving is
\[
  \big[\log_2(32/17)-.437(\log_2(32/17)+\log_2(9/8))\big](.74/24.1)
                 - 2/300
                  = .006828390\ldots > \eta .
\]
The two bounds count shared gates and at most \(w^2\)
ordered bank values per literal physical cross-pair inside
the smaller mask. They require no bank-product reuse
between any two distinct tiles. Finite rounding in
n,d and constants from the product palette are absorbed
in \(O(\cdot)\). Width one could use direct products.

## 3. Batch the fixed maps, not the varying products

For this fixed q and w, enumerate the single local tape
in the canonical F-label coordinate order. Let
\(R=q^3+R_1\). Its left linear map is an \(R\times q^2w\)
**fixed integer** coefficient matrix, and similarly the
right one. Stack the physical-data copies of the I tiles
as columns of the varying matrix for each of those two
maps. Both maps are thereby two fixed-by-varying dense
linear multiplications with outer axes \(O(q^3)\) and I.
After forming every private and nonprivate gate's two
linear forms, evaluate the R ordered products *within*
each column. These are all the paired data products in
this proof; no mixtures of tiles multiply each other.
The total count is
\[
            I R=Q^3(1+O(q^{-1/304}))
                =Q^3(1+O(Q^{-1/288800})).
\]

The product values from only the \(R_1\) nonprivate gates
now form an \(R_1\times I\) array of varying data. Multiply it
on the left by the fixed \(q^3\times R_1\) local decoder
restricted to these gates. Apply for each output the
additional one subtraction of its own private value.
The decoder never needs to multiply an \(O(q^3)\)-width
matrix of **all** gates; that would be outside the strict
thin region. The private-isolate property, not merely
near-leading rank, is essential to this deduction.

For these three linear matrix calls, the pinned
[Uznański universal asymmetric dense theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex)
(appendix “Work and product counts below the threshold,”
lines 1705–1734, and the universal integral circuit)
has outer exponents \(a=3,b=3(950-1)\) in base q, so
the strict inner logarithmic cutoff is
\[
                             \frac{ab}{a+b}=3-\frac3{950}.
\]
Both \(2+1/300\) for the two input maps and \(3-1/304\)
for the restricted output decoder are strictly below
it; the last gap is \(0.0001315789\ldots\).
All constants and the aspect ratio here are fixed as m
grows; format rounding is absorbed in the strict gap.
The theorem supplies \(O(q^3 I)=O(Q^3)\) scalar arithmetic
per call. It is an integral bilinear algorithm for arbitrary
associative rings: specializing one operand to fixed scalar
coefficients makes every product there a scaling by one
fixed central scalar. Thus these are **linear subroutines**,
not black-box dense products of two independent physical
data matrices. Finally decoding the private values and
scattering the q³ local outputs back to their unique physical
edges costs \(O(Q^3)\). This uses no Fourier, divisions, or
operations whose data-ring characteristic must match any
label characteristic.

## 4. Replay and nearest prior

Run `python3 replay_rr_subfield_batched_polywidth.py`.
It verifies an exact width-three tape on local GF(4) blocks
inside GF(16), 64 tiles, explicit fixed input/decoder
matrices applied jointly, and all 4,096 outputs in the
noncommutative data ring \(M_2(\mathbb F_7)\). The local
template has 64 private, 64 shared and 512 literal
bank products; the example is an exact identity test,
not a small product-count saving. The finite replay
applies fixed maps directly; the dense thin theorem
justifies the asymptotic cost, not the fixture timing.

Directly using a dense product on each C935 subfield tile
would request \(q^4\) outputs and pay at least that many
products even though only \(q^3\) belong to the affine
mask. More generally the physical-coordinate dense-call
model of C935 already charges
\(\Omega(Q^3w^{3/4})\) when w grows; the fixed-matrix batching
here is not in that model. Unlike the [vector/tensor-power
comparison](../../astra-C/C-FMM-933-dense-rectangle-prior-baseline-for-vector-mask-powers.md),
this is one field product and one physical incidence
coordinate; all cross-coefficient couplings of field
multiplication are intact. The proof fixes both slope
cosets to obtain *smaller affine operators*, not disjoint
complete on-mask rectangles.

The closest algorithmic prior includes
[Alman–Vassilevska Williams, Lemma 11](https://arxiv.org/html/2610.06783v1)
and [Karingula–Lovett, Theorem 2.1](https://arxiv.org/html/2610.15663v1)
on selected entries. On physical sides \(Q^2,Q^2\) and
\(E=Q^3\) requests, the KL combinatorial bound uses
\(\min(E,Q^4/k^s)\). Their hypothesis for width w
requires \(w^{6k}\le Q^2\); with \(t=\lceil\log_2 w\rceil\)
this gives \(k^t\le kQ^{(\log_2 k)/(3k)}\), always far
below Q for the admissible fixed k and polynomial
width here. Hence direct substitution leaves the
\(E\sum_s\binom ts6^s=E\,7^t\) bound instead of O(E).
This is only a comparison to the stated guarantee, not a
claim that improved analysis of a prior circuit is impossible.
AVW's displayed leaf bound and the corresponding bounded
integer/running-time accounting likewise do not provide
the literal all-ring leading product coefficient on this
operator. Output-sparse multiplication is different:
no off-mask value is assumed to vanish.

The general transferable idea is to batch a **fixed-input**
linear circuit for a rank tape whose private output gates
are diagonal in their routing. It is not a new dense
matrix multiplication theorem, a claim of absolute
bibliographic priority, or a method to compute this polynomial
width over **every** label extension degree.
