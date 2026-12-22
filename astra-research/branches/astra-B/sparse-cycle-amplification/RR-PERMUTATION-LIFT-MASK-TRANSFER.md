# Transfer of near-output-rank masked multiplication to arbitrary graph lifts

**Scope.** This is a new transfer from the *matching plus literal
bank* certificates, not a transfer theorem for arbitrary tensor
decompositions or for total operation counts. It applies even to
fixed edge permutations chosen adversarially before the matrix
inputs. The mask is prescribed: no condition on omitted entries
of the full product is assumed.

## 1. Exact lift rule

Let \(G=(L,R,E_0)\) be a bipartite output mask. At width w,
suppose a signed ordered-product certificate has:
1. a partition of \(E_0\) into literal matchings, each with a
   private formula correct after its own crossing corrections;
2. \(P\) total private products, and a shared bank of \(B\)
   distinct literal ordered crossing lane monomials from physical
   row/column pairs (possibly outside \(E_0\)).

For any integer \(D\ge1\) and for each base edge \(e=(i,j)\)
an **arbitrary** permutation \(\sigma_e\) of \([D]\), define the
mask \(\widehat G\) on \(L\times[D]\) and \(R\times[D]\) by
edges \(((i,c),(j,\sigma_e(c)))\). This is a D-fold covering
with \(|E(\widehat G)|=D|E_0|\).

For each base matching and each tag c, take exactly the
lifted edges \(((i,c),(j,\sigma_{(i,j)}(c)))\) of that matching.
They are again a matching and all these sets partition the
lifted outputs, because the projected edge and its left tag
determine exactly one of them. Run the same private formula
on each lifted matching, using the corresponding physical
rows and columns. For each base bank key of ordered lanes
\((i,\ell;j,\ell')\), compute all \(D^2\) lifted pairs
\[
           A_{(i,c),\ell}\,B_{(j,c'),\ell'},\qquad c,c'\in[D].
\]
The right tag may have come from the permutation on a
*different* edge of the current matching, not the base crossing
edge \((i,j)\). Therefore this uses all \(D^2\) pairs, not
just the D prescribed edges of the crossing pair if it
happens to be on mask. This distinction is essential and
all extra pairs are explicitly charged. The untouched
private identities give every lifted output exactly, over
the same arbitrary associative unital data rings. Thus
\[
       P_{\mathrm{lift}}\le DP+D^2 B,\qquad
       P_{\mathrm{lift}}/(D|E_0|)
            \le P/|E_0|+D B/|E_0|.
\]
This need not hold with P and B taken from an arbitrary
dense low-rank decomposition: the partition into independent
liftable matchings, and the known list of literal crossing
keys, are indispensable hypotheses. A special case D=1 is
the old mask, but most lifted masks are not disjoint copies.

## 2. Concrete polynomial tradeoff on the ordinary RR bases

Use the audited one-shot RR geometry in
RR-ORDINARY-DIVISORS-AND-GENUS-OVERSHOOT.md,
or its correct (though for unlifted \(H\ge2\) otherwise dominated)
vector version RR-VECTOR-INTERCEPT-GLOBAL-CODE-POWER.md.
Set the width \(w\le Q^{H/250}\) and lift degree
\(1\le D\le Q^{H/125}\) for binary or ternary label fields.
For fixed odd label prime \(p\ge5\) one may instead take
\(w\le Q^{H/(90p)}, D\le Q^{H/(40p)}\).
All sufficiently large label degrees work, uniformly in H,
and all edge permutations are allowed. The number of ordered
products is
\[
                       D|E_0| (1+O_p(Q^{-\eta_p H}))
\]
for a fixed \(\eta_p>0\).

For completeness, re-optimize the global code dimension for
this lift rather than spend only the very small slack of
the earlier unlifted theorem. The following are the upper
exponents (base \(Q^H\)) of the *lifted* relative bank,
where \(\gamma=n/m\) up to \(O(1/m)\), \(\alpha\) is the
width exponent, \(\delta\) is the lift exponent, and d
is the largest even integer \(\le a nH\).
The prior palette factor \(|U|^H=Q^{o(H)}\) is included in
the \(o(1)\) of the relative exponent.

- Binary: \(\gamma=.74/24.1+O(1/m)\), \(a=.264\) and
  \(\tau=\log_2(32/17)\). Private threshold
  \(a\gamma/2>.004=1/250\);
  lifted bank exponent
  \(2\alpha+\delta+
       \gamma(a(\log_2(9/8)+\tau)-\tau)+o(1)<-0.003+o(1)\).
  Thus the common \(D\le Q^{H/125}\) is conservative
  (in fact \(D\le Q^{H/100}\) fits the same binary choices).
- Ternary: \(\gamma=4.3/165+O(1/m)\), \(a=.308\),
  \(\tau=\log_3(81/29)\).
  Private threshold \(a\gamma/2>.004\); lifted bank
  \(2\alpha+\delta+\gamma(a-\tau)+o(1)
      <-0.0003+o(1)\).
- Other odd p: \(\gamma=1/(12.2p)+O(1/m)\), \(a=.275\),
  and \(\tau=-\log_p((1+(p-1)/p^2)/p)>.9\).
  Private threshold \(a\gamma/2>1/(90p)\); lifted bank
  \(2\alpha+\delta+\gamma(a-\tau)+o(1) <-0.003/p+o(1)\).

In H=1 this expands the C4-free affine family to **every**
permutation lift of it. Such a lift also remains C4-free:
a lifted 4-cycle must use distinct projected base rows on
each side (two same-fibre rows cannot share a neighbour)
and hence projects to a base 4-cycle. For \(H\ge2\), the
unlifted vector base can admit excellent complete-rectangle
partitions; the next section chooses lifts of those bases
which do not.

## 3. Large nonrectangular families and a matched restricted-model separation

Fix H,S and any \(\delta>0\) within the corresponding range,
take a tag alphabet \(D=\lfloor Q^{\delta H}\rfloor\) (or the
largest power of p below it), and choose shifts \(\xi_e\)
independently uniformly on the tags, setting each
\(\sigma_e(c)=c+\xi_e\) in the tag group. A candidate lifted
\(K_{t,t}\) uses t distinct projected base vertices on each
side; two distinct vertices in the same fibre have no common
neighbour because each base edge is lifted bijectively.
If its t² base edges are available, its probability is
\(D^{-t^2}\): distinct edges prescribe independent shifts.
There are at most \((N_{\rm base}D)^{2t}\) candidate labelled
bicliques. For each fixed
\[
                         t>2(H+S+\delta H)/(\delta H)
\]
the union bound tends to zero as Q grows. Consequently
the construction above applies to lifts with no \(K_{t,t}\),
even if the base graph has many large rectangles.
Translations are just an existence subclass: the algorithm
above works for arbitrary unrelated permutations. To make
the existence finite and deterministic, pick tags of
prime-power size and exhaust a \(t^2\)-wise independent
shift family: label base edges by distinct elements of an
extension of size at least \(|E_0|\), evaluate a polynomial of
degree \(<t^2\), then project its values onto the tag vector
space. Any t² prescribed values are jointly uniform by
Vandermonde inversion; the same union bound gives a good
seed. No setup-time performance claim is needed for the
product bound.

For such a \(K_{t,t}\)-free lifted graph a **physical dense
rectangle cover** is polynomially weaker. The model
evaluates full dense products on fixed physical row/column
subsets and common contracted lane chunks, and stitches the
desired outputs from the covered entries. It can evaluate
off-mask values too, use overlapping block outputs, and
allow arbitrary partitions of the lane contributions. A
full \(a\times v\times b\) block with \(a\ge b\), lane width
\(v\ge1\), has exact product count at least
\(\max(ab,av)\) by flattenings (already over fields).
If \(e'\) marked edges lie in its rectangle, the elementary
Kővári–Sós–Turán count gives
\(e'\le C_t a b^{1-1/t}\): on the b side sum
\(\binom{\deg}{t}\), which is at most \((t-1)\binom at\);
Jensen bounds average degree by
\(t-1+O_t(a\,b^{-1/t})\). If \(b\ge v^{t/(t+1)}\), the
\(ab\) flattening is \(\Omega_t(e' v^{1/(t+1)})\).
Otherwise \(av\ge ab(v/b)\ge e' v^{1/(t+1)}\).
So each rectangle needs at least this many products.
For each marked edge, the block lane widths covering it
must sum to at least w, and for \(1\le v\le w\),
\(v^{1/(t+1)}\ge v w^{-t/(t+1)}\). Summing over blocks gives
\[
                     \Omega_t(|E(\widehat G)|w^{1/(t+1)}).
\]
One may equivalently truncate \(v>w\) to w in the counting.
This is a barrier for **full dense rectangle** calls under
physical coordinates; it is not a rank lower bound for
general linear maps mixing rectangles or for formulas
specialized to the missing entries inside a rectangle.

## Prior-method attempt

The recent dense leading-one theorem of
[Uznański](https://github.com/izulin/thinmatmul) is a stronger
reference for the **unlifted** vector masks: their coordinate
halving yields complete rectangles. In an arbitrary lifted
mask it is not legitimate to reuse those rectangles with a
fixed assignment of row and column tags, because the right
tag on an edge can depend on both projected endpoints.
Running the old circuit independently for all \(D^2\) fixed
tag pairs and ignoring omitted edges pays \(D^2\) rather
than D times base output scale. The full dense rectangle
barrier above quantifies the failure of repairing that idea
by smaller overlapping complete computations; it does not
exclude a distinct nonrectangular adaptation of the prior
dense method. Classical random graph lifts, e.g.
[Brito–Dumitriu–Harris](https://doi.org/10.1017/S0963548321000249),
are established graph objects, not a claim of prior
construction of this matrix multiplication certificate.

## Exact finite replay

`PYTHONDONTWRITEBYTECODE=1 python3 replay_rr_permutation_lift_transfer.py`
checks 1,184 ordered width-two outputs in M2(Z) on four distinct
finite permutation lifts, using complete matching partitions and
counterterms split into literal monomials. The lift bank was actually
saturated to all 29,232 possible tag pairs (14,478 used). In particular
10,312 uses have a valid base crossing edge but an **off-lift** pair;
charging only D instead of D² copies of that base key would be
incorrect in these fixtures. Another 11,520 uses cross off the base
mask. One fixture starts from two complete 4×4 rectangles (32
K3,3's) and its nonuniform permutation lift has no K3,3 at all.
This tests exact routing and negative controls, not asymptotic setup.
