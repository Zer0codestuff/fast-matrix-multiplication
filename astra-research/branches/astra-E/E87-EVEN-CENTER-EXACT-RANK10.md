# The even-LITA center packet has unrestricted rational rank 10

This is a local lower bound for the ten summands in `_center`, **not** a
bound for all of matrix multiplication, and does not rule out jointly
rewriting center and non-center products.

Use the center chart (x,y,z,P,Q,m) with ordinary x,y,z, absorb its first two
cyclic weights into P,Q, and set
(h=(t+1)/(t+2)), (d=x-y), (	au=(1+1/h)(x+y)+2z). The pinned packet is

[
 operatorname{cyc}(P,x,x+hz)+operatorname{cyc}(Q,y+hz,y)
 -{t^3\over8}sum_{a,b\in\{\pm1\}}ab(m+ad+b\tau)^{\otimes 3}.
]

The label `cyc` denotes a sum of three cyclic permutations. This follows
by setting P and Q to the two scalar-weighted `u+a*x+b*p`/companion factors,
and m to `base` in the source. It holds in its six-dimensional chart; below
we check that the physical chart has rank six in the target n=30,32,34.

**Six simultaneous substitutions.** In any rank-r decomposition first
choose independent terms for the P and Q directions of the first factor
and project along those terms. Their images in the P,Q quotient are
independent because the tensor's two P,Q slices are independent. Repeat
in the second and third factors. Earlier substitutions retain the chart
vectors x,y,z,m pointwise, so no later P,Q slice changes. The result uses
at most r−6 terms and is the last four-cube sum of the displayed formula,
plus the six arbitrary-vector corrections replacing P and Q. In each
mode an m slice therefore changes only by a linear combination of the
two ordinary dyads (x\otimes(x+hz)) and ((y+hz)\otimes y). Even if every
substitution adds m into its arbitrary vector, **there is no coefficient
containing m in two legs**, since each correction contains at most one m
and the sign sum cancels every such cube coefficient.

The fixed part of each m slice is (-t^3(d\otimes\tau+\tau\otimes d)/2).
Use rows y,z and columns x,z. The unreweighted 2×2 minor has entries
(left[\begin{smallmatrix}0&-2\\2&0\end{smallmatrix}\right]), unaffected by
either dyad correction. Thus every m slice has matrix rank at least 2.

Any of the three tensor factor spaces now has concise dimension at least
3: it contains at least two independent directions in span(x,y,z) from
a neighboring m slice, and a direction outside span(x,y,z) from its own
nonzero m slice. If the remaining tensor had rank ≤3, each set of three
decomposition factors would be independent. At least two terms are
active in the first m slice. Their second factors must annihilate the
second m coordinate individually: double contraction in first and
second m is zero, and third factors are independent. At most one term
can then be active in the second m slice, contradicting its rank≥2.

Hence r≥6+4=10, exactly the pinned upper bound. The proof works in any
characteristic-zero field with this independent chart and t≠0. We do not
infer a uniform claim about the full tensor rank at any dimension.
