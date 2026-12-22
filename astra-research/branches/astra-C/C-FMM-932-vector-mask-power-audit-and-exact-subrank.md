# C932 · Audit of global-code tensor powers and exact asymptotic subrank

**Independent audit PASS** for B's
RR-VECTOR-INTERCEPT-GLOBAL-CODE-POWER.md, on the full vector intercept
identity, the literal fixed-format tensor power, and uniformity in
the power H. A separate exact asymptotic subrank follows below.

## Power and bank audit

Let the label field be fixed $K=F_Q$, and use $H$ copies of its
already fixed role/evaluation spaces, not a new curve with genus
depending on H. The linear lift from prime-field symbols into each
$L(B)(E)$ is injective; evaluation at all roles reconstructs the
length-n word. Applying that lift on each of H coordinate blocks
of a single length-nH code preserves the global dimension d, even
if some coordinate blocks of an individual codeword are zero.
For each vector type, choose displacement $s_j,r_j$ in the same
residue fibre in the j-th coordinate, once for the whole fibre.
Since their local product-evaluation residues agree after
multiplication by each $v_j$, the componentwise subgroup lies
in the kernel of the type projection. Nonzero displacements
give injective slope and abscissa maps on that subgroup. Variation
of each intercept vector beta is an independent translation
and covers all physical incidences once.

For any intercept target dimension S and any fixed coefficients
$\mu_j\in K^S$, use the symmetric K-bilinear map
$B_u(v,z)=\sum_j\mu_j u_jv_jz_j$ into $K^S$. The cross offset is
$B_u(\lambda,v+\lambda)+H_u(v+\lambda)-H_u(v)$, with the origin
terms cancelling. In odd characteristic the correction
$H_u(v)=-B_u(v,v)/2$ leaves $B_u(\lambda,\lambda)/2$. In binary
the polarization calculation is coordinatewise in an arbitrary
vector space of coefficients and leaves
$B_u(\lambda,\lambda)+H_u(\lambda)+\sum_i v_i\lambda_i B_u(e_i,e_i)$.
Only positions of the global basis-index support of $\lambda$
can vary, so at most $2^{\mathrm{wt}}$ vectors, not that number
raised to S. Zero offsets and coincident vector values do not
increase the bound. There are exactly $E/|M|^H$ physical pairs
per crossing type and vector offset: choose a, then a constrained
x, then b freely, and y uniquely. This is independent of S
except for the prefactor E.

The bank count may take a union over all possible product palettes
$\vec u\in U^H$; this multiplies the one global weighted enumerator
by at most $|U|^H$. Its strict negative margin is
$\exp(-\Omega_p(nH))$, with $n=\Theta_p(m)$ in the previous
construction. Taking m sufficiently large absorbs $|U|^H$
uniformly for **all H**, including unbounded H at this same fixed Q.
The floor of the even dimension d costs at most 2 globally and
the strict exponent difference in the width constraint scales
linearly in H, so it too is uniform starting at H=1. Nothing
factors the global circuit as a product of the old one-coordinate
circuits: this is one code across nH coordinates, not a
multiplication of relative error factors $1+\varepsilon$ per axis.

For $S=H$ and $\mu_j=e_j$ the physical condition is exactly all
H individual affine incidence tests. The data width $w=w_0^H$
just groups the H lane labels, and every tensor monomial is the
product of the old H monomials once: no replacement of arbitrary
grouped data arrays by rank-one arrays is presumed. There are
$Q^{3H}$ independent output rows under flattening, giving the
matching lower for tensor rank and geometric border rank.
Therefore $\widetilde R_F(T_{Q,w_0})=Q^3$ for the stated
fixed-format family. For $w_0>1$ the ordinary and border one-shot
ranks are strictly larger by the independent Koszul lower. All
these statements are after finite field label preprocessing,
which is not a statement about total arithmetic time.

## Separate corollary: exact asymptotic subrank of these regular masks

In fact let G be **any finite biregular bipartite graph**, without
isolated vertices, on n rows and m columns, with e edges, and
let $T_{G,w}$ be its width-w selected-output tensor. (The
left and right degrees may differ.) Then over every data field
both ordinary and monomial asymptotic subrank are exactly
$$
     \widetilde Q(T_{G,w})=\widetilde Q_{\mathrm{mon}}(T_{G,w})
          =\min(nw,mw,e).
$$
Here subrank is the largest diagonal tensor obtainable by
restriction, not a product count for evaluating all outputs.
This conclusion is independent of the preceding upper
construction and holds also at much larger widths.

To verify tightness, number rows i from 0 to n−1, columns j from
0 to m−1 and lanes $\ell$ from 0 to w−1. For integers
$L>w,N>n$, assign the three injective integer weight maps
$$
  A(i,\ell)\mapsto L i+\ell,\qquad
  B(j,\ell)\mapsto LN j-\ell,\qquad
  C(i,j)\mapsto -L(i+Nj).
$$
Their sum is zero on every supported monomial. The maps are injective
on the displayed separate mode bases; in particular each output
edge is determined by its mixed-radix pair number. Under the uniform
distribution over the ew support triples, biregularity gives independent
uniform-looking marginals on the three bases (only marginal uniformity
is used, not statistical independence of the three legs). Their
entropies are $\log_2(nw),\log_2(mw),\log_2 e$. The tight
three-tensor subrank theorem of Strassen, as recalled in
[Christandl–Vrana–Zuiddam, *Asymptotic tensor rank of graph tensors*](https://arxiv.org/abs/1609.07476),
Theorem 1.37 and Corollary 3.22, gives the lower $\min(nw,mw,e)$
even for monomial restrictions on tensor powers. The opposite
inequality is each flattening dimension bound. No claim is made that
a single copy has that exact ordinary subrank.

For the vector-affine mask above, n=m=$Q^{H+S}$ and
e=$Q^{2H+S}$, both degrees $Q^H$, so this gives
$\min(Q^{H+S}w,Q^{2H+S})$. In the scalar fixed-format range of B,
$\widetilde Q_F(T_{Q,w_0})=Q^2w_0$ and
$\widetilde R_F(T_{Q,w_0})=Q^3$. Consequently the irreversibility
ratio is $3/(2+\log_Q w_0)$, and both the minimum and maximum
values of the asymptotic spectrum on these particular tensors are
explicit. This is a calculation of the endpoints, not a classification
of all intermediate spectral functionals.
