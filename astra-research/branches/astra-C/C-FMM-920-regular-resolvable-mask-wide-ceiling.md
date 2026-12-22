# C920 · Wide intrinsic ceiling for resolvable masks, not just affine geometry

Let a simple bipartite graph have n row vertices and m column vertices.
Suppose every column has exactly Δ row neighbors, and the column
vertices partition into K nonempty classes such that two columns in
the same class have disjoint row neighborhoods. Call the class number
the center key; there is no condition on overlaps between classes.
For the width-w selected-output multiplication tensor T on this
graph, over every data coefficient field,
$$
  \widetilde R(T)
  \ \ge\ \left(\frac{m^3}{3K-2}\right)^{1/3}\!
     \max\left\{(\Delta w)^{9/4},
        \widetilde R(\langle \Delta^2,\Delta w,w^2\rangle)\right\}^{1/3}.
$$
Equivalently the first candidate is
$(m^3/(3K-2))^{1/3}(\Delta w)^{3/4}$, using square exponent $9/4$.
Ordinary and border rank are at least the reported values (for border
rank use the algebraic closure). The symmetric statement can be applied
on the row side instead whenever it has the corresponding resolution.
No data-size bound or algebraic interpretation of the labeling key is
needed. The formula is a lower bound even for a graph whose optimal
algorithm is not a geometric bank algorithm.

## Proof: random center-key layer, weighted by class size automatically

Use C918's three-copy Laurent degeneration, center each copy on its
column site P, and rotate the copies so that each other site is once
the varied original L. An integer key in $0,\ldots,K-1$ is visible to
both P and the original edge site E. There are exactly $m^3$ triples of
center columns and at most $3K-2$ possible values of their key sum.
Even if the key classes have differing sizes, a most populous sum
layer contains at least $m^3/(3K-2)$ **actual center triples**, not
merely key triples. The sum-of-squares Laurent weighting of C918 kills
every term outside that layer. Two surviving center triples cannot
share a variable at one site: that site already identifies the other
two centers, the key sum then fixes the third key, and different
centers of that same key have disjoint row neighborhoods. All blocks
have equal wire sizes because the column degrees are all Δ.

Use the cyclic role rotation to obtain, per center triple, a square
multiplication tensor of dimension $\Delta w$. Alternatively use the
transitive role rotation to obtain pair dimensions $\Delta^2,\Delta w,w^2$.
Apply the identical-summand spectral rank property and degeneration
monotonicity exactly as in C918, then take cube roots. The proof never
uses four-cycle freeness, the affine incidence equation, or the sizes
of pairs of *different*-key intersections.

## Nonlinear classes of masked outputs covered

Let the label sets be $U=F_Q^r$, $V=F_Q^s$ and $B=F_Q^b$ and ask for
the $Q^{r+s+b}$ positions $y=\Phi(a,x)+b'$ between rows $(a,b')$ and
columns $(x,y)$, where $\Phi:U\times V\to B$ is an **arbitrary function**.
For any fixed point $(x,y)$, each a determines one b', so $\Delta=Q^r$.
The key x partitions the points into $K=Q^s$ classes whose neighborhoods
are disjoint within each class (because b' and x already determine y).
The formula above applies with $m=Q^{s+b}$. Consequently, for symmetric
$r=s=d>0$, the same leading-rank width ceiling as in C918 scales with
d: width $w=\lfloor Q^\alpha\rfloor$ with
$\alpha>d\,\alpha_*$ forces exponent strictly above $2d+b$.
It follows already for $\alpha>7d/9$ using only the square exponent.
Neither statement requires $\Phi$ to be bilinear or even an explicit
polynomial. This complements C912's upper transfer, which does require
a compatible bilinear/affine predicate chart. This extension does not
give lower bounds for arbitrary selected-output patterns without a
resolvable neighborhood class.

For asymmetrical r,s the square-cycle certificate is already explicit:
it forces exponent strictly above $r+s+b$ for
$\alpha>r/3+4s/9$, or for the reversed bound after swapping the two
roles. The transitive variant can be evaluated by the primary tight
rectangular exponent as in C918. This is a threshold for a leading
output-size bound, not an assertion that the threshold is sharp.
