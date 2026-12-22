# C925 · Why the single-output-leg rank-metric relaxation cannot close binary cycles

This is a scoped negative finding, not an upper bound on tensor rank.
For the binary width-two cycle $C_{2n}$, consider only the standard
rank-metric necessary condition on the **output routing code** of a
putative r-product formula. For every output test vector
$c\in\mathbb F_2^{2n}$, the binary word of r tested routing coefficients
must have Hamming weight at least the rank of the resulting slice
matrix. The best possible length in this relaxation is at most $3n$.
Thus the relaxation by itself cannot improve the exact forest/cycle
lower bound $4n-2$ for $n\ge3$, regardless of optimizing all  $2^{2n}$
test constraints.

Proof: let $c_e$ be the output-test bit at edge e. The slice matrix,
after a fixed row/column-lane order permutation, is two identical
copies of the bipartite adjacency matrix of the support graph of c.
Its rank is at most twice the maximum matching size $\nu$ of
that support (every nonzero minor supplies a matching), over F2 or
any field. Partition all $2n$ edges into n pairs sharing their
row vertex. Use the 3n-bit word consisting of every $c_e$ and
one XOR of the two bits in each pair. A pair with one active edge
contributes weight two; a pair with both active contributes weight
also two; an inactive pair contributes zero. The word weight is
twice the number of active pairs. Every matching uses at most
one edge from each pair, so this meets the necessary rank-metric
inequality for every possible output test vector. The map is
injective because the first 2n bits are copied verbatim.

This code is not an algorithm: it specifies only tested possible
output route forms, with no compatible pair-factor tensors.
The mismatch is structural rather than a small-field obstruction:
on a fixed physical row, if one actually tried to compute its
two width-two outputs from the local two one-edge products and
one common product, the corresponding isolated star's rank is four
(C922). Thus the missing constraints are the compatibility among
the tested rank-one factors, not another scalar condition from
this one output-code weight spectrum alone.
