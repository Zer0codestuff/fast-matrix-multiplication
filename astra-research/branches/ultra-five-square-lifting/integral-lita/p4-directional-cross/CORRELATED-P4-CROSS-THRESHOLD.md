# Cross-layer routing defeats the literal P4 matching threshold

The previously proved critical exponent is exact when matching the
three native edges inside each disjoint P4 at every node. It is not
invariant under tensoring the source and compiling ordinary
rectangular subproducts across the layers. This note gives a small,
explicit separation, on several independently verified square sources.

## A 16-cell, seven-rectangle template

In physical trace coordinates let P be the four cells
000, 010, 110, 111. Its middle edge varies axis 0; its endpoints
vary axes 1 and 2. On two P copies use two-bit physical indices.
The product support is exactly the disjoint union of these boxes
(the three columns respectively list the sets on axes 0,1,2):

    {1}       {1}       {0,1}
    {3}       {3}       {3}
    {2,3}     {3}       {2}
    {0}       {0,1,2}   {0}
    {1,3}     {3}       {1}
    {0,1,2,3} {3}       {0}
    {2}       {2}       {0,2}

Their counts are individually verified in the exact checker. This is
not the four boxes given by independent endpoint matching. The mirror
reverses axes 1 and 2 and complements both bits on all three axes,
which preserves the physical support of this oriented path.

Within any product of P4 components, a Cartesian box projects in each
layer either to one vertex or to one physical edge. If two axes varied
there, that projected local box would have a four-cell face, which
does not occur in a path. Thus each source layer's term label is
constant or depends on exactly one packed physical index. Normalize
the three incident forms at every virtual dyad to their common
primitive rays; the scalar multipliers and the original gate weights
then depend on at most that one packed index, so they can be absorbed
into an incident form. This yields an exact linear restriction of the
ordinary rectangular matrix-product tensor for the box. In
particular, arbitrary integer weights in the original paths do not
require equal weights or fractional scalar products. The partition
checks and formal restriction prove every macro Brent coefficient
without materializing its enormous raw square tensor.

## The exact square separation

Let the source have r slots and c P4 paths of each middle color.
Tensor it twice. In action A take endpoint matches in every layer.
In action B use the seven-box template or its mirror on all c²
ordered pairs of short-centered paths (split the quota floor/ceil);
also independently switch a fixed number x of short-centered
path-times-homogeneous-singleton tuples from endpoint matching to
the middle pair. Use all endpoints elsewhere. The exact x values are
169965 for rational 30, 169584 for monic 30 and 246101 for monic 32.
They fit in the homogeneous singleton bank without selecting a lift
slot. The two class families in B are disjoint, so no word is used
twice. The packet histograms and exact prices are reproduced by
certify_square_cross.py.

For the degree-e test moments use t=e/3, alpha=(e-1)/2:

    volume         (t,t,t)
    short face     (e-2,1,1)
    middle lambda (alpha,1,alpha)
    long lambda   (alpha,alpha,1).

A and B both strictly contract the volume moment. B also strictly
contracts each of short face, middle lambda and long lambda. The
five signs are checked by pure rational outward arithmetic, not
floating-point trust in the optimizer.

The full direct arithmetic exponent follows from the same-degree
potential V^t(K + Phi + C Lambda), with the shape-only phi/lambda
families of the earlier critical square proof, eta=1-t. For sufficiently
large spread use B: lambda_short is suppressed relative to lambda_long,
and the two nonshort phi terms are bounded by lambda_long. Choosing
C fixed large gives a strict negative term covering the largest
face there. On the bounded-spread complement use A: increases of
Phi+C Lambda are bounded before multiplication by V^t, so large
constant K absorbs them using strict leading slack. It is essential
that both actions have leading slack; no circular choice of a
cutoff depending on K is needed. The fixed source contraction keeps
ceiling error bounded, and terminal classical operations are covered
by the short-face term. This is an all-aspect bound.

| Verified source | Pure P4 threshold, approximately | Explicit two-layer box bound |
|---|---:|---:|
| rational 30, 11874 terms (F91) | 2.7550830070557 | 2.7550823196 |
| monic-seven 30, 11877 polynomial slots | 2.7551426372968 | 2.7551419402 |
| monic-seven 32, 14183 polynomial slots | 2.7551798927418 | 2.7551792953 |

The exact weaker-menu lower remains valid, and the difference is
small numerically but strict. A separate three-layer rational30
atlas achieves 2.7550812 by the same five strict tests. Its
solver-independent verifier checks every local word partition, each
integer quota, the raw volume total, and the outward moments.
None of these numbers is an unrestricted matrix multiplication
exponent comparison.

## Clustered monic closure

For a fixed child rectangular shape, view the sum of input/recovery
maps of the calls using it as a split tensor of coefficient maps.
Before contraction with the child product, an individual map tensor
may have low terms. If a family of calls with exactly the same lower
bilinear map has a coefficient-map tensor sum divisible by u^d,
then replacing the rectangular product by that common map retains
the divisibility. This is just linearity of contraction with the
one map. It requires the map-tensor identity, not merely cancellation
after specialization or agreement of child dimensions without a
common deterministic policy. The same argument preserves the maximum
aggregate degree. It extends an explicit monic factor per packet to
a certified cluster of packets.

For the monic witnesses the polynomial source is H+L, with all
prefix H terms explicitly degree two and the collective singleton
sum L divisible by u² with aggregate degree at most three. In a
macro component word freeze the positions occupied by L and the
specific prefix components elsewhere. All atlas and quota choices
in this construction ignore the individual L gate labels. A prefix
box supplies a fixed rectangular carrier; for all choices at the L
positions it uses the same lower child map, shape and continuation.
The sum of these calls' coefficient-map tensors is the product of
that carrier with L at the frozen positions, so child substitution
preserves the factors u² and aggregate grade bounds at each of
those positions. Changes from A to B are only on homogeneous
prefix classes. In particular grouping a prefix edge with a tail
slot is safe collectively when performed identically over all tail
labels. Arbitrary regrouping of individual tail labels is not safe.

With k macro layers the normalized scale is the old scale to the
kth power, and u^(2k) is the removed monic factor, while the
aggregate maximum degree per node is at most 3k. The two bases'
normalized scales remain coprime. A fixed depth cap, padding, shift
of the monic powers, evaluation and Bezout recover the ordinary
integer output. Polynomial overhead is polylogarithmic for any fixed
macro program, so the strict slack gives O(n^2.75517930) for the
two-layer monic comparison. This is an exact ordered-ring algorithm,
not a new finite rank over Z.

Replay from integral-lita:

    python3 -B p4-directional-cross/certify_square_cross.py
    python3 -B p4-directional-cross/certify_macro_policy.py p4-directional-cross/rational30-k3-e20812.json
