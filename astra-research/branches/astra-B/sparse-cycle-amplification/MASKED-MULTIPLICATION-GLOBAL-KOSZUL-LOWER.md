# An unrestricted Koszul rank lower bound from graph degrees

**Theorem.** Let E be any finite simple bipartite graph. Its
width-w masked multiplication tensor has one output
\(\sum_{\ell=0}^{w-1}A_{x,\ell}B_{y,\ell}\) per edge (x,y).
Let \(d_y\) be the column degrees; for all fields F, its ordinary
tensor rank (exact ordered products) satisfies
\[
 R_F \ \ge\
 \max_{u\ge1,\ u\ \mathrm{integer}}\left\lceil
       {u+w-1\over u}\sum_y\min(u,d_y)\right\rceil .
\]
The symmetric bound using row degrees also holds. In particular,
if there are M edges and maximum column degree \(\Delta>0\),
\[
                       R_F\ge M+\left\lceil {M(w-1)\over\Delta}\right\rceil.
\]
For the affine-incidence mask, \(\Delta=Q\) and \(M=Q^3\), giving
\(R_F\ge Q^3+Q^2(w-1)\). This is an unrestricted lower bound:
gate supports, overlap, off-mask products and cancelling
coefficients are arbitrary. It is not a square-multiplication
exponent claim or an upper bound.

The same bound holds for **geometric border rank** over the algebraic
closure of F. The projection and wedges are linear in the tensor,
and having flattening rank at most \(Rinom{a-1}{w-1}\) is
Zariski closed by minors. No such restriction was needed for
the ordinary rank proof.

This proof uses the standard Koszul flattening, with an explicit
rational-function projection tailored to all stars *simultaneously*.
The degree-parameter refinement is independent of the private
tape or Riemann–Roch construction. No claim is made here of priority
against all previous rank lower bounds.

## Projection and wedge map

Write the tensor before projection in three factor spaces as
\[
 \sum_y\sum_{x\sim y}\sum_{\ell=0}^{w-1}
             a_{x,\ell}\otimes b_{y,\ell}\otimes c_{xy}.
\]
Fix a positive integer u, put \(q=w-1\), \(a=u+q\) and let
\(P\) have basis \(e_1,\ldots,e_a\). Work over a scalar extension
with sufficiently many distinct evaluation nodes. This is safe
for a lower bound over F: extending an F-decomposition and
projecting its first factor can only give an upper bound on the
target rank, not make it harder. Choose distinct \(z_t\) for the
a projection nodes and \(c_x'\) for the physical row addresses,
with the two sets disjoint. Send
\[
              a_{x,\ell}\ \longmapsto\
                  \sum_{t=1}^a {z_t^\ell\over z_t-c_x'}e_t .
\]
The constant monomial is \(z_t^0=1\) even if \(z_t=0\).
The projected tensor on a fixed physical column y has the form
\[
 \sum_{t=1}^a e_t\otimes b_y(z_t)\otimes C_y(z_t),
 \qquad
 b_y(z)=\sum_{\ell=0}^{w-1}z^\ell b_{y,\ell},\quad
 C_y(z)=\sum_{x\sim y}{1\over z-c_x'}c_{xy}.
\]

Apply the ordinary Koszul flattening
\[
 \Phi: C^*\otimes\Lambda^q P\longrightarrow
               B\otimes\Lambda^{q+1}P,\qquad
 \xi\otimes v\mapsto\sum_t \xi(C_y(z_t))\, b_y(z_t)\otimes(e_t\wedge v)
\]
on the y-th disjoint block. Both the domain output-edge
coordinates and codomain B_{y,\ell} coordinates split by y,
so the global rank is the sum of the block ranks. For one
rank-one product \(x\otimes b\otimes c\), contraction \(\xi(c)\)
and restriction to the span of b reduce this flattening to
\(v\mapsto x\wedge v\). Its rank is at most
\(\binom{a-1}{q}\), by picking a basis whose first vector is x
when x≠0. This argument works in characteristic 2 as well:
exterior algebra is alternating, even when the sign −1 equals 1.

## Exact block ranks

Consider a generic kernel candidate on the y block, written
\(\sum_{|S|=q}\xi_S\otimes e_S\). In the codomain wedge \(e_T\)
with \(|T|=q+1=w\), its coefficient in the vector space of the
w B-lanes is
\[
       \sum_{t\in T}\pm \xi_{T\setminus\{t\}}(C_y(z_t))\,b_y(z_t).
\]
These w vectors \(b_y(z_t)\) are independent by the usual
Vandermonde determinant on distinct nodes. So the kernel
conditions for each fixed S are precisely
\(\xi_S(C_y(z_t))=0\) for all \(t\notin S\).
There are a−q=u such nodes. The rectangular Cauchy matrix on
those u nodes and the \(d_y\) address nodes has rank
\(\min(u,d_y)\). For completeness any square submatrix of size
s is nonsingular, because a linear combination of its s reciprocal
functions has a numerator of degree ≤s−1, so vanishing on
s distinct non-pole nodes forces the numerator zero and each
simple-pole coefficient zero. This also handles a total
d_y=0 as rank zero.
The kernel conditions separate by S, giving the exact block rank
\(\binom a q\min(u,d_y)\) even if u<d_y. Divide the sum of these
ranks by \(\binom{a-1}q\), whose ratio is
\(a/(a-q)=(u+w-1)/u\). This proves the claimed integer bound.
For w=1, q=0 and taking u≥Delta recovers output flattening.
For the affine mask all nonvertical lines and points have degree Q.


## Independent replay scope

Run PYTHONDONTWRITEBYTECODE=1 python3 replay_masked_koszul_lower.py.
This assembles each wedge coefficient literally and performs
exact finite-field elimination, over characteristic 2, 3 and 17.
It checks 112 individual column blocks on the order-three affine
mask and an irregular graph (including isolated columns), both
partial-rank and injective regimes. With repeated nodes as a
negative control, the sum of compared block ranks drops by 54.
C's independent derivation reproduced Vandermonde separation,
the Cauchy kernel condition and the exterior rank ratio.
