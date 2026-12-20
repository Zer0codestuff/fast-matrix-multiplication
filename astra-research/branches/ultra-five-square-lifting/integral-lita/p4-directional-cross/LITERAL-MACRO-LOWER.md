# Lower bounds for all literal physical macro box routings

The exact P4 threshold from the earlier work assumed one-layer
matching decisions and is strictly beaten by correlated routings.
Here the routing may choose arbitrary tensor powers of the same
source palette and arbitrary disjoint literal Cartesian boxes in
each component-word support. The following three lower tests still
hold. They apply to separate thin-terminal solves and formal
bilinear rank, not arbitrary linear recombination, arbitrary
recurrence families, or ordinary matrix multiplication in general.

Each original component is a P4 path, binary edge, or singleton, and
its physical cell graph changes one physical axis along an edge.
A literal box is connected by single-axis moves. At every layer,
its projection stays in a local component along those moves even if
the changed physical-axis word alters multiple bits. In a P4 a local
Cartesian projection is either a singleton or an edge. In particular
one layer's variable word coordinates can belong to at most one
physical axis. It is also legitimate to state the lower bound directly
for the recorded component-word palette, without assuming that any
larger physical coordinate representation has no extra connections.

## Volume and short face

For a component word with g paths and h binary edges the support size
is 4^g 2^h and every box contains at most 2^(g+h) cells. Thus at isotropic
moment t<1 the total box price is at least

    4^g 2^h * (2^(g+h))^(t-1),

which is exactly the endpoint compounding price. Summing this product
over component words makes the normalized volume moment subharmonic
at the original volume-pressure root e_vol:

    s^e_vol = r - 12c - 6b + (6c+3b) 2^(e_vol/3).

A stronger face test survives in skewed shapes. For monomial
d_i^beta d_j d_k, the box price is |X_i|^beta times the number of
fixed (j,k) coordinates in the box. On any fixed (j,k) fiber, the
sum of the beta powers of piece sizes is at least the beta power of
the whole fiber, by concavity for 0<beta<=1. That is attained by full
fiber grouping and the entire lower price factorizes across source
layers. One local path has exactly one edge affecting i. One gets
the same beta root as for the pure menu:

    s^(2+beta) = r - (3c+b)(2-2^beta).

Thus at shape growth (x,y,z) sorted increasingly, beta*x+y+z
continues to be a lower bound for arbitrary literal macro box
routing. In the region where this term dominated the earlier
sharp pure-P4 model, its constructive upper still applies, so the
optimal rate is unchanged even in the enlarged literal model.

## A long-direction lower moment

For directional test exponents (1,alpha,alpha), let q=1/(1-alpha).
Attach nonnegative weight to each local cell. Require infinity-norm
at most one on a local edge of the exponent-1 color, q-norm at most
one on every other edge, and each individual weight at most one.
On a path centered on the uncompressed color, uniform weight
2^(alpha-1) has total 2*2^alpha. On a path where that color is an
endpoint edge, give weight 1 to its outside endpoint and weights
w,v,w along the remaining three-cell path. Require w^q+v^q<=1.
By equality in Hölder the optimal total for this pattern is

    1 + max(2w+v) = 1 + (1+2^(1/alpha))^alpha.

The endpoint edge with its weight-one outside endpoint obeys the
infinity constraint. A singleton has weight one. An independent
binary edge has total at least its price 2 or 2^alpha by the same
uniform rule for its orientation.

Use the product weights on a macro component word. On a literal
box, varying factors separate by the physical axes to which their
layer coordinates belong. On each of the two alpha axes the product
weights have q-norm at most one, even after restriction to an
arbitrary subset of the bit strings of that axis. On the other
axis use the infinity condition. Hölder now bounds the total box
weight by its actual directional price. The product dual weight
therefore gives a further subharmonic root e_long=1+2alpha:

    s^e_long = r-12c-6b + 2c 2^alpha
                + 2c (1+(1+2^(1/alpha))^alpha)
                + b(2+2 2^alpha).

These tests are valid for any selected finite macro depth at a
node. Summing subharmonic rows over a finite tree proves the
corresponding lower exponent: the maximum of
(e_vol/3)(x+y+z), beta*x+y+z, and z+alpha(x+y).
Each test monomial has exponents in [0,1] and is at most the
product of the ideal lengths clipped below by 1. At a terminal
with minimum ideal side at most fixed S this product is at most
S times the largest actual face (actual sizes are upward rounded).
Thus the lower bound does not require that a macro never overshoots
a thin cutoff; it requires only the stated thin-terminal and
separate-solve model. The same proof works with any finite
library whose one-step normalized rows are all at least one for
the chosen common test.

The isotropic lower roots for rational30, monic-seven30 and
monic-seven32 are approximately 2.75503435371, 2.75509378118 and
2.75513408215. These are below our known constructive square rates;
do not infer the upper/lower gap has closed there. The exact skew
face region above is closed. Related literature on disjointness
rectangle partitions and spectral methods is
[Alman and Li, arXiv:2509.14489](https://arxiv.org/abs/2509.14489).
This is a routing-specific packet lower, not a claim about their
general circuit model.

Replay exact rational brackets:

    python3 -B p4-directional-cross/certify_macro_lower.py
