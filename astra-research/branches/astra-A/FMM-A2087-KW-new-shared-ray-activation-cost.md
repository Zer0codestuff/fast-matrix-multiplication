# A2087 — A shared new slice ray across two disjoint native pairs costs two products

Consider four native coefficient-bank rays a,b,c,d, in distinct
packets with pairwise disjoint opposite marginals. Over F2 suppose
a+b=c+d=z, where z is not already a slice ray. A two-pair activation
uses actual arbitrary matrices Z,W: it adds Z to the banks a,b,
adds W to c,d, and puts Z+W on the new ray z. More general field
variants use the known nonzero relation scalars, without changing
the col/row spaces used below.

For a pair of existing matrices M₁,M₂ with disjoint intrinsic column
marginals U₁,U₂ and disjoint intrinsic row marginals V₁,V₂, let Z
have rank k. The total old-bank rank change from adding Z to both
is nonnegative. By the Sylvester estimate, it is at least
`2k − dim(col Z∩U₁) − dim(col Z∩U₂) − dim(row Z∩V₁) − dim(row Z∩V₂)`.
The two dimension sums are at most k each. If this pair's change
is zero, then col Z and row Z decompose as the direct sums of their
respective intersections; in particular each is included in the
corresponding sum of the two old marginals.

It follows that any true two-pair activation (both Z,W nonzero,
and Z+W≠0) costs at least one product. To cost exactly one,
both pair changes must be zero and rank(Z+W)=1. Assume now the two
pairs' combined column marginals are disjoint. Since these contain
the column images of the two updates, rank(Z+W) is at least both
rank Z and rank W. Thus both matrices would be rank-one. The
zero-pair-cost condition then requires each of their two factor
lines to occupy an *individual* old marginal on the respective
pair, not merely a generic vector of the summed marginal space.
The column and row lines are now distinct across the two pairs
because all four packets are distinct and pairwise separated.
Two such dyads have rank-two sum, a contradiction. Swapping the
two modes gives the same conclusion under disjointness of combined
row marginals. Thus combined overlaps in both opposite modes
are necessary for a one-extra-product two-pair activation.

## Application and scope

A2063 found 852 abstract four-packet contacts leading to a maximal
fusion of all 153 original products. In A2085, exactly 636 are actual
native slice-ray contacts. Across those 636 specified contacts the
combined opposite marginals of the two native pairs have zero
intersection on **both** opposite axes. A2085 verifies this by
physical binary matrix ranks of each actual bank and independently
enumerates all cost-zero pair updates in their supported spaces
(877 unique pair banks). The one-extra-product two-pair route is
therefore impossible on these contacts. The already constructed
two-plus gates realize the overhead two, not merely an overcover.

This is not a lower bound for all ways to add a new ray. In
particular, three or more independent native pair presentations
of the same new ray may jointly sum to a rank-one activation
despite pairwise separation, and changes of other rays may help.
Those are the next concrete constructive directions, not more
binary flip-only exploration or repetition of the same two gates.
