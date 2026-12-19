# Two exact small binary cases and a balanced-parity bound

This note concerns a scalar dot product with arbitrary bilinear measurements over F₂. The data are not restricted to the classical products. One measured product may fail.

For length two the exact fixed minimum is six; for length three it is nine. The exact adaptive counts are five and seven, respectively. Fixed triplication is therefore optimal in these two cases. The general fixed optimum remains open here; the logarithmic additive gap in UNRESTRICTED-FAULT-RANK.md does not require triplication to be optimal.

## Length three: reducing the complete search to eight parity patterns

The unrestricted field-size obstruction rules out seven or fewer measurements. Suppose eight were sufficient. Decompose the measurement dyads into connected components, as in the main proof. Nonzero projected scalar targets in the components have ranks whose sum is at least three. Every component needs at least twice its target rank plus one. If there are multiple active components, the only way to fit eight is two components with target ranks one and two. But the rank-two component needs at least six over F₂, and the rank-one component at least three. Thus the eight-measurement circuit would be connected.

For a connected list with total left and right ranks three, the dyad span has dimension at least five, so its parity dimension is at most three. It cannot be two: a projective class contains at most two positions, and there are only three nonzero lines in a binary two-dimensional parity space. Thus the parity dimension is exactly three. Every parity column is a nonzero binary triple and has multiplicity at most two. Enumerate the multiplicities up to the invertible linear action on the seven triples. There are exactly eight possible orbits, all spanning three dimensions.

For each orbit enumerate all three-dimensional full-support right row spaces V⊂F₂⁸ by reduced echelon basis. There are 34,041 of them per orbit. The left row space U must be orthogonal to the span of the coordinatewise products of V and the three parity rows. The target representation x is constant on each projective parity class. Enumerate these 0/1 choices and test whether the three vectors x·V are independent modulo that product span. If not, no possible left space gives a rank-three target. If they are independent, enumerate the available left row bases and test full support and target rank explicitly. Every rank-three scalar form is equivalent to the dot product under input changes, so testing rank suffices.

The exact enumeration finds zero witnesses. Thus nine is necessary and three copies of each original dot product attain it. The length-two exhaustive control in verify_unrestricted.py separately ranges over every multiset of nonzero rank-one binary forms; six is optimal.

    c++ -O3 -std=c++17 binary_dot3.cpp -o /tmp/binary-dot3
    /tmp/binary-dot3

## Balanced null checking: a larger unrestricted conditional gap

Suppose a fixed binary dot circuit of n-term rank has N=2n+s measurements and corrects one fault. Assume its literal parity sum is zero, so the all-ones vector belongs to its measurement kernel K. This applies to many constructions that pair two independent complete computations, but is not assumed for the general logarithmic lower bound.

Let x represent the desired dot product in the measurement coordinates. Every x+k for k∈K has weight at least n, by matrix rank. Because K contains all ones, its complement also represents the same dot product, so the weight is at most N−n. Thus the signed sum

    F(k) = Σ_i (−1)^(x_i+k_i)

has absolute value at most s. When two nonzero parity columns agree, the target coefficients agree in those positions, by erasing the pair. Every nonzero parity column therefore contributes one Walsh character with coefficient equal in magnitude to its entire multiplicity. Averaging F² over the uniform kernel eliminates cross terms. Zero parity columns, if any, are inactive and may be discarded, leaving

    s² ≥ E F² = Σ_g multiplicity(g)² ≥ N.

Consequently any active fixed circuit with this balanced parity has at least 2n+√N measured products, while adaptive correction still takes 2n+1. If inactive measurements are present, discard them first; their removal preserves the all-ones relation only when their net dyad sum is zero. The statistical lower bound just stated is therefore explicitly for the active balanced list, not for arbitrary unused padding.
