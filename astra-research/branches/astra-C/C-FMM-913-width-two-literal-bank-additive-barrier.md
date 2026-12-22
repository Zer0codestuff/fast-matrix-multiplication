# C913 · An additive-overhead obstruction for the literal width-two bank

**Architecture bound, not a rank lower bound for the masked tensor.**
Let a bipartite graph have e>0 edges, maximum degree on the row side at
most Δ, and no four-cycle. Suppose all e width-two dot products are
partitioned into matchings, and within each matching the construction
uses the width-two tape of B's MULTI-DIAGONAL-INCIDENCE-THEOREM.md:
one shared first-lane product, one private product per target, and
literal two-leg corrections supported on individual physical crossing
pairs. Shared first-lane products **may be memoized** across matchings
having the same physical endpoint sets. Corrections can be arbitrarily
refactored within each physical crossing pair and arbitrarily memoized
across occurrences. They may not mix physical pairs in one correction
factor, or repurpose shared/private products from other matchings as
corrections. In this architecture, even with endpoint memoization,
$$
  R\ \ge\ e+\Omega(e\,\Delta^{-3/5})
$$
as $\Delta\to\infty$, with an absolute constant. For the affine-plane mask
this is $Q^3+\Omega(Q^{12/5})$, while the intrinsic Koszul lower bound in
B's separate result is $Q^3+Q^2$ for width two. Thus tightening the literal
bank alone cannot reach that stronger benchmark; a different tape or
correction architecture is needed. With no shared-first-lane
memoization the simpler bound is $Q^3+\Omega(Q^{5/2})$.

## Count distinct physical corrections

With first-lane sums A and U over a matching, its two inhomogeneous
vectors at position i are denoted $(a_i,b_i)$ and $(u_i,v_i)$.
Start from the shared AU and one private
$(A-a_i+b_i)(U-u_i-v_i)$ per i, subtracted from AU. At a physical
crossing pair of row j and column h, j≠h, the resulting error in output
j is $(a_j-b_j)u_h$ and in output h is $a_j(u_h+v_h)$. These two
coefficient matrices are linearly independent over every field:
the first has nonzero $b_j u_h$ where the second is zero, the second
has nonzero $a_j v_h$ where the first is zero. Correction restricted
to this physical pair consequently needs at least two rank-one
products even if rebased or redirected. Distinct physical pairs
cannot share a literal correction product by definition. A crossing
pair could occur only in a matching containing its row; the row
belongs to at most Δ matchings (one requested edge in each). So if
the matchings have respective sizes $k_i$, there are at least
$$
     \Delta^{-1}\sum_i k_i(k_i-1)
$$
distinct physical crossing pairs. Singleton matchings have zero
crossings and at least two products for their own width-two dot.
In the model they may be implemented by the same tape, with unique
same-pair first-lane product; no degeneration can beat the two-product
price if it retains the literal-bank grammar.

## Count memoized first-lane products

Group matchings by their ordered physical endpoint sets (not the
order within a set). Within each signature σ there is one literal
first-lane product, and no coefficient support allows such a product
to equal a private term or either canonical correction; the model
charges the classes separately even if alternative same-pair
corrections are used. Its endpoint sets have equal size $k_\sigma$,
and it is used by $c_\sigma$ matchings. These matchings are
edge-disjoint and use $c_\sigma k_\sigma$ incidence edges. By C908's
four-cycle bound there are at most $k_\sigma+k_\sigma^{3/2}$ edges
on those endpoint sets. Hence
$$
   c_\sigma\le 1+\sqrt{k_\sigma},\qquad
   e=\sum_\sigma c_\sigma k_\sigma .
$$
Each private product is associated to a distinct desired pair. Its
two factors have a nonzero second-lane coordinate on the two target
vertices, respectively, and no other second-lane coordinates. Thus
no two distinct target pairs can memoize their private products.
The initial price is at least e plus the number g of signatures.

Give signature σ the probability $p_\sigma=c_\sigma k_\sigma/e$,
and put $K_*= \sum_\sigma p_\sigma k_\sigma\ge1$. By Jensen on
$x^{-3/2}$,
$$
    \frac g e
       =\sum_\sigma\frac{p_\sigma}{c_\sigma k_\sigma}
       \ge\frac12\sum_\sigma p_\sigma k_\sigma^{-3/2}
       \ge\frac12 K_*^{-3/2}.
$$
The correction count divided by e is at least
$2(K_*-1)/\Delta$. If $K_*\le \Delta^{2/5}$, the signature term is
at least $\tfrac12\Delta^{-3/5}$. Otherwise the correction term is
at least $2\Delta^{-3/5}-2/\Delta$. This proves the claimed order
without an equal-group-size assumption. If first-lane gates are
not memoized, replace the signature term by $1/K_*$ (same proof with
$c_\sigma=1$ for each ordered matching) and split at
$K_*=\sqrt\Delta$.

The lower bound excludes asymptotically tighter overhead only in this
particular grammar. It allows arbitrary exact signed/field bank
routing on single physical pairs, but not a different width-two tape,
mixing different physical coordinates in the bank or preprocessing
that can share corrections among physical pairs jointly.
