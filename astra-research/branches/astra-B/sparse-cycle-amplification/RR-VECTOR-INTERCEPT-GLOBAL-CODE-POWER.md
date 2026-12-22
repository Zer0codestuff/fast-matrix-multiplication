# Structured masks with vector intercept: uniform global coding and exact seed asymptotic rank

> **Prior-comparison correction (after the proof/replay).** The theorem
> below is a valid alternative construction, but the power consequence
> is not a new frontier, nor is the vector-mask upper for \(H\ge2\).
> For any balanced d-regular mask \(G\), split its \(2h\)-fold power
> into two blocks; fix one side of the endpoint tuple in the first
> block and the opposite side in the second. This partitions the
> requested outputs into complete \(d^h\times d^h\) rectangles,
> irrespective of input sharing between blocks. [Uznański's dense thin
> multiplication](https://github.com/izulin/thinmatmul) therefore gives
> leading one, even with quadratic total arithmetic in each rectangle,
> for base lane width \(w_0<d^{1/4}\); this is stronger than the
> powers claimed below. An unpaired coordinate for odd powers costs
> only a fixed factor in width within each block after fixing that
> edge, and strict thin-width slack absorbs it.
>
> The ostensibly coupled vector family has an equally explicit cover
> whenever \(H\ge2\). Split coordinates into nonempty \(I,J\),
> fix \(a_I,x_J\), and hold
> \(\beta=b+\sum_{j\in J}\mu_j a_jx_j
>       =y-\sum_{i\in I}\mu_i a_ix_i\) fixed. Free \(a_J,x_I\)
> give exactly one complete rectangle. Every physical requested
> output fixes this \(\beta\) uniquely, so there is no overlap or
> overbilling. Tile its longer axis by the shorter power-of-Q
> length and use the same dense-thin theorem. This covers
> \(\alpha<1/6\) in \(w\le Q^{\alpha H}\) uniformly for \(H\ge2\)
> (and \(\alpha<1/4\) for even H), stronger than the upper below.
> Only the single-coordinate nonzero affine-mask construction
> remains outside this rectangle reduction.


**Theorem (analytic; fresh audit requested).** Fix a label prime \(p\),
and let \(K=\mathbb F_Q\), \(Q=p^m\) with all sufficiently large m.
For arbitrary integers \(H,S\ge1\) and fixed
\(\mu_1,\ldots,\mu_H\in K^S\), consider width-w multiplication
with input rows indexed by \((a,b)\in K^H\times K^S\),
input columns by \((x,y)\in K^H\times K^S\), and compute only
\[
                        y=b+\sum_{j=1}^H\mu_j a_jx_j .
\]
There are \(E=Q^{2H+S}\) requested scalars.
For \(w\le Q^{\alpha_p H}\) there is an exact signed-ternary circuit
over **every associative unital data ring** using
\[
                   E\big(1+O_p(Q^{-\eta_p H})\big)
\]
ordered data products, with \(\eta_p>0\). The constants and lower
cutoff on m do **not** depend on \(H,S,\mu_j\), which may vary
arbitrarily. Take \(\alpha_2=1/150,\alpha_3=1/166,\alpha_p=1/(55p)\)
for \(p\ge5\). This is a product bound, not a time bound or a
dense matrix multiplication claim.

**Fixed-format consequence.** Write \(T_{Q,w_0}\) for the
ordinary 3-way affine-incidence masked multiplication tensor
with scalar intercept and one slope/abscissa (\(H=S=1\)).
For each sufficiently large **fixed** \(Q=p^m\), and every
fixed integer \(1\le w_0\le Q^{\alpha_p}\), over every data
field \(F\),
\[
 \begin{split}
 R_F(T_{Q,w_0}^{\otimes H})
     &=Q^{3H}\big(1+O_p(Q^{-\eta_p H})\big),\\
 \widetilde R_F(T_{Q,w_0})&=Q^3 .
 \end{split}
\]
The same leading formula holds for geometric border rank of the
powers, by squeezing between the output flattening lower and
this exact upper. Single-copy (geometric border) rank strictly
exceeds \(Q^3\) for \(w_0>1\) by the earlier Koszul theorem.
The equality for asymptotic rank is hence a genuine reduction
under tensor powers, not a lower bound coinciding with the
one-shot exact rank or an attempt to just power a known formula.

## 1. One global code, not componentwise evaluation of the old algorithm

Use the audited one-coordinate geometry of
RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md:
the fixed scalar label field K, \(n\) role places, additive
type quotient \(M\), map \(\pi:K\twoheadrightarrow M\),
Riemann–Roch evaluation spaces, and constant palette U of
nonzero products. For each projected type \(t\in M\), there
is a chosen pair \(s_t,r_t\in K^\times\) in the same affine
evaluation fibre, with product \(u_t=s_t r_t\in U\).

Choose **one** \(\mathbb F_p\)-linear code of dimension d and
length \(nH\), concatenating H blocks of n residue-symbol
slots. Each block gives a K-valued lift of its code values by
the one-coordinate \(L(B)\) section. The image \(V\subset K^H\)
of the complete code is a subspace of dimension d; disjoint
coordinate blocks and injectivity of the global code ensure this.
We do not take a tensor product or separate codes on the H
blocks. Choose d largest even integer ≤
\(.437 nH\) (binary), \(.466 nH\) (ternary),
or \(.45nH\) (other odd p), with the same proven generator
expectations, systematic in binary and unrestricted odd.
The matching size is \(k=p^d\), a square.

For projected vector type
\(t=(\pi(x_j)-\pi(a_j))_{j=1}^H\) set
\(s=(s_{t_j})_j,\ r=(r_{t_j})_j,\ u=(u_{t_j})_j\).
Use componentwise products \(s\odot v,r\odot v\).
The stipulated RR residue multiplication implies
\(\pi(s_j v_j)=\pi(r_j v_j)\) in each block, so
\[
 \mathcal D_t=\{(s\odot v,r\odot v):v\in V\}
\]
is an additive subspace of size k in the homogeneous type
fibre. Like before, for each t partition its whole affine
fibre into full cosets of this subspace. In one coset with
representative \((a_0,x_0)\), write
\(a_v=a_0+s\odot v,\ x_v=x_0+r\odot v\). Use one independent
vector intercept \(\beta\in K^S\) per matching and put
\[
 \begin{split}
 b_v&=\beta-\sum_j\mu_j s_j x_{0,j}v_j+H_u(v),\\
 y_v&=b_v+\sum_j \mu_j a_{v,j}x_{v,j}.
 \end{split}
\]
The offset \(H_u(v)\) is specified below. All rows and columns
in a matching are distinct (the slope and abscissa maps on V
are injections). Every physical on-mask output belongs to
exactly one matching, because its (a,x) fixes the coset and
its b fixes β. This proof includes zero slope and abscissa.

## 2. A single conditional offset pool in a vector space of any dimension

For fixed \(u,\mu_j\), write the vector-valued symmetric
label form \(B_u(v,z)=\sum_j\mu_j u_jv_jz_j\in K^S\).
Expanding the physical crossing between \(v\) and \(v+\lambda\)
in the exact order gives the offset
\[
 y_{v+\lambda}-b_v-\sum_j\mu_j a_{v,j}x_{v+\lambda,j}
  =B_u(\lambda,v+\lambda)+H_u(v+\lambda)-H_u(v).
\]
In odd label characteristic choose \(H_u(v)=-B_u(v,v)/2\);
the offset is exactly \(B_u(\lambda,\lambda)/2\), i.e. **one**
vector for each relative label λ and palette assignment u.
Isotropic λ or arbitrary linear dependencies among the
\(\mu_j\)'s cause no issue: a copy of an on-mask physical
product used as a crossing is still a valid literal bank key.

In binary choose a single \(\mathbb F_2\)-basis \(e_1,\ldots,e_d\)
of \(V\) from the global generator and, in that basis, set
\(H_u(v)=\sum_{\ell<q} v_\ell v_q B_u(e_\ell,e_q)\).
Its polarization in the vector space \(K^S\) is the same
two-term correction as before. Thus the crossing is
\[
 B_u(\lambda,\lambda)+H_u(\lambda)
   +\sum_\ell v_\ell\lambda_\ell B_u(e_\ell,e_\ell).
\]
There are at most \(2^{\mathrm{wt}(z)}\) vectors, where \(z\)
is the **global** basis index of λ. This bound does not
factor into S pools and has no \(Q^S\) loss. The label
coefficients do not multiply any data input.

For each nonzero relative λ, let \(c_\lambda\in\mathbb F_p^{nH}\)
be its global residue codeword. Each nonzero place symbol
forces the appropriate role coordinates of the physical
crossing type \(t+\pi(r\odot\lambda)\) to zero. This condition
uses that both \(s_{t_j}\) and \(r_{t_j}\) remain in the common
affine fibre, not that any product u equals 1. All such
role blocks are disjoint among the nonzero positions of the
codeword. For each fixed crossing type and fixed vector
offset the number of ordered physical pairs is exactly
\(E/|M|^H\): choose a, then a constrained x, choose b freely,
and y is fixed by the offset. Thus for each relative λ the
old per-codeword bank fraction still applies, with at most a
factor \(|U|^H\) to take the union of possible palette
assignments. The bank contains literal ordered lane
monomials; no coefficient rescaling or fake rewriting of a
physical pair is used.

## 3. Uniform prices and the fixed-format power identification

Repeat the single-coordinate weighted enumerator proof with
the length n replaced by \(nH\). The negative margin in its
base-p logarithm is \(-\Omega_p(nH)\), when \(w^2\le k\),
with the same width thresholds because \(d/2\) now grows
linearly in H (floor of d loses at most 2, not per block).
In particular \(|U|^H\exp(-\Omega_p(nH))\le Q^{-\eta_pH}\)
for all sufficiently large m, uniformly in H. The C892
signed private tape per matching uses \(k+(w-1)\sqrt{k}\)
products, and the number of matchings is exactly \(E/k\).
The private relative excess also decays as \(Q^{-\eta_pH}\)
by the strict margins in the ordinary-divisor theorem.
No positive characteristic for the data ring is involved.

For the tensor-power consequence take \(S=H,\ \mu_j=e_j\)
the coordinate unit vectors, and \(w=w_0^H\) with contracted
lane tuples indexed by \(H\) copies of \(\{1,\ldots,w_0\}\).
The equality of the physical operator and
\(T_{Q,w_0}^{\otimes H}\) is then literal after grouping sites:
the \(j\)-th clause is \(y_j=b_j+a_jx_j\), and the ordered
lane monomials are exactly the tensor-product monomials.
The lower bound \(Q^{3H}\) follows from output flattening,
and therefore yields the stated limits. Pointwise ordinary
rank can be strictly larger since the lower has extra terms
for \(w_0>1\). Powering a one-shot formula of size \(Q^3(1+\epsilon)\)
would instead have relative excess \((1+\epsilon)^H-1\).
The global code is essential to obtain the exponentially
vanishing relative bound.

Taking \(S=1\) and all \(\mu_j=1\) is a genuinely coupled
scalar-intercept mask, not a tensor power: a single incidence
equation sums over all H coordinates and there are only
\(Q^{2H+1}\) outputs. More generally the physical density in
matrices with \(N=Q^{H+S}\) rows/columns is
\(Q^{-S}=N^{-S/(H+S)}\), regardless of the vector labels.
For finite fixed large Q, the theorem is uniform on sequences
with \(H\to\infty\) as well as on \(Q\to\infty\).

## Literature scope

The whole-product sparsity promise in
[Output-Sparse Matrix Multiplication Using Compressed Sensing](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.40)
is not assumed; omitted entries here may be arbitrary.
[Vrana, Partial and weighted matrix multiplication](https://arxiv.org/abs/2408.15728)
does study prescribed partial matrix multiplication tensors,
and reductions from weighted matrix multiplication under
support-rank hypotheses. Its abstract does not establish
this exact leading-one ordinary rank and this particular
bilinear incidence family; this note makes no exhaustive
priority claim. The conditional many-mode graph-tensor
results of [Brand et al.](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.11/LIPIcs.CCC.2026.11.html)
use a different graph-to-tensor construction.

## Exact finite replay

Run `PYTHONDONTWRITEBYTECODE=1 python3 replay_rr_vector_intercept_power.py`.
First, independently form all 256 and 4,096 tensor monomials of
F2-label, width-two seed powers H=2 and H=3 from literal Kronecker
products, and compare them as full ordered coefficient-support
sets to the vector-incidence power layout. Next replay exact
physical matchings at label F16 and F243 with nontrivial product
palettes and a common generator affecting multiple coordinates:
F16 powers H=2,w=4 and H=3,w=8, F243 power H=2,w=4, and
F243 coupled non-power mask H=3,S=2,w=3. Across the four fixtures,
all 9,984 crossed offsets and role conditions are exact, and all
298 sampled ordered M2(Z) outputs match direct dot products.
The script distinguishes bank uses from literal keys and the
counts differ, including on the H=3 true power. It is not a
finite proof of the asymptotic bank margin, which is analytic.
