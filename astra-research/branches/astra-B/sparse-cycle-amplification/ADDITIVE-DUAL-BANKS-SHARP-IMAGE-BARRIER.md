# Sharp pointwise-product image bound for additive matching maps

Companion scope only; not a tensor-rank lower bound for the incidence
operator. Let F_q have odd characteristic and let f:F_q→F_q be an
additive bijection. Then

    |{z f(z):z∈F_q}| ≥ √q.

Equality is attained for every square q by f(z)=±bar(z). In the
dual-bank matching where all terminal gates are explicitly charged,
any orientation of the symmetric pair of reciprocal quotient outputs
uses Ω(q^(5/2)) terminal-bank gates in this additive class. Thus the
square construction's lower-order power of q is order-optimal in
this class even if one designs a completely different slope order.

**Proof.** Write E_s=ker(f−s I), k_s=|E_s|−1, for s∈F_q. Because f is
injective, k_0=0. The nonzero E_s partition F_q^*, hence sum k_s=q−1.
Let B_d={z:z f(z)=d}; B_0={0}. For a fixed nonzero difference v,
a collision between z and z−v is equivalent by additivity to

    v f(z)+z f(v)=v f(v).

If s=f(v)/v then this is the affine solution set v/2+E_(−s). Since
there are k_s choices of v having this slope, ordered collision count
is

    sum_d |B_d|² = q + sum_s k_s(k_(−s)+1)
                   = 2q−1 + sum_s k_s k_(−s).

For s≠0 the two eigenspaces intersect only in zero, since
characteristic is odd. They are subspaces over the prime field and
their dimension sum is at most h. Consequently
((k_s+1)(k_{-s}+1)≤q), so
(k_s k_{-s}≤(√q−1)^2) by the arithmetic-geometric mean applied
to k_s+1 and k_-s+1. Hence (2k_s k_{-s}≤(k_s+k_{-s})(√q−1)).
It follows that the nonzero collision count is at most
((q−1)(√q+1)), including the q−1 diagonal pairs. Cauchy–Schwarz
then gives ≥(q−1)/(√q+1)=√q−1 nonzero outputs d and the zero output
adds one. Conjugation attains exactly the subfield, by surjectivity of
the ordinary finite-field norm on nonzero elements.

**Bank consequence.** For any nonzero d in the image, the unordered
slope pairs {a,c} with (a−c)f(a−c)=d form a nonempty regular Cayley
graph; f additive gives (-z)f(-z)=z f(z), so the graph is well-defined.
If a slope pair is oriented to assign the leaf, slopes active as
leaves for that d form a vertex cover. A nonempty regular graph
needs at least q/2 vertices in a cover, by counting its edges and
the degree of one vertex. Thus at least q/2 leaf slopes incur the
terminal offset d, for every d≠0. Each such pair yields q distinct
intercept bank keys. Different offsets for the same leaf line map to
distinct remote points. Therefore the number of literally charged
terminal banks is ≥q²(√q−1)/2, with two products per bank, within
the exact routing model. The proof says nothing about eliminating one
or both products by altering the local identity, or mixing globally
across product banks with a different factorization.

**Rigidity in the square equality case.** If q=r² is odd and the image
has size exactly r, all nonzero slopes with k_s>0 must attain
equality in the displayed bound. Thus E_s and E_-s each have size r,
there are exactly r+1 slopes, and their eigenspaces have half-dimension
over F_p. Pick distinct slopes s,t; their eigenspaces U,W are
complementary. For every other slope w, its eigenspace, projected
onto U along W, is an isomorphism by dimension and disjointness.
Writing its vectors x+y gives
(y=(w-s)/(t-w)·x). Thus at least r−1 distinct nonzero scalars send
U onto W. Relative to one such scalar, at least r−1 scalars fix U.
The multiplicative stabilizer of U together with 0 is a subfield:
closure under sums follows from linearity of U and finite
injectivity of nonzero multiplication; closure under products and
inverses is immediate. It has at most r elements by evaluating all
its elements on any nonzero x∈U. Hence it is exactly F_r, and both
U,W are F_r-lines. It follows that f is F_r-linear.

Every F_r-linear endomorphism is (f(z)=alpha z+βbar z):
the coefficient space has dimension four over F_r and the formula
is injective by evaluating at 1 and at any z≠bar z. A scalar f alone
has only one slope so here β≠0. The slope set is the translate
(alpha+β{z:N(z)=1}), of size r+1, and equality forced it to
be invariant under sign. The norm-one set itself is sign-invariant;
therefore that set would also be invariant under translation by
(2alpha/β). A nonzero translation consists of p-cycles and
cannot preserve a set of size r+1, which is not divisible by p.
Thus (alpha=0): **equality occurs exactly for nonzero scalar
multiples of conjugation**.
