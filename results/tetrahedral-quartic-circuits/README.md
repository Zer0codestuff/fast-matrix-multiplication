# Crossing pieces evaluated by trilinear geometry: the tetrahedron and every four-tensor

**Conditional on the named recent spectral-geometry
preprints, the unrestricted division-free arithmetic circuit exponent
of the unit tetrahedral tensor contraction over every fixed field is
at most 3.598 = 1799/500.** Equivalently, for every fixed positive
epsilon the ordinary four independent dense n-by-n-by-n input arrays
on the four vertices of K4 can be contracted in O(n^(3.598+epsilon))
field operations, including additions. The strongest comparator found
is Wang--Cao--Li--Gao, arXiv:2611.37796, Proposition 38, giving
[27/8, 4-23/120000]. This closes more than 64% of that interval.
It is an upper bound, not a sharp exponent or a change to ordinary
matrix multiplication. The improvement applies as well to the
universal asymptotic circuit exponent of **arbitrary fourth-order
coefficient tensors**, and to weighted tetrahedra (formula below).
This is a nonuniform exact field-arithmetic circuit bound, not a practical speed or bounded-constant implementation claim. The conditional inputs are explicitly identified below: the integral crossing and spectral-geometry theorems, the all-field rectangular matrix-multiplication upper bound, and the sharp universal three-tensor format theorem of 22 December 2026. The elementary compiler identities and rational comparison are proved here; the cited preprint theorems are not independently established by this note.

The two ingredients are deliberately separated. The exact existing
crossing identity decomposes a matching into pieces that each have
small rank across one of two incompatible cuts. Instead of explicitly
enumerating the dense row/column tables as in the dense-graph crossing
recursion, use **one joint trilinear tensor** for each table. Its
ordinary matrix multiplication part and its otherwise arbitrary
crossing coefficient tensor share a single spectral functional.
The new sharp universal rectangular tensor-rank theorem of 22 Dec
then bounds their combined price by tilting the weighted median,
not by separately maximizing the two ranks. This yields a simple
analytic bound, with just an exact rational comparison at the end.

## 1. Local pair tables, with a single common spectral functional

Label the four vertices 1,2,3,4; the edge ij carries n independent
labels and its variable is summed exactly once. Split only the
matching 14,23, retaining the four other edges. For this matching use
the integral simultaneous crossing pieces of arXiv:2611.38525v1
Lemma 6.7 (v3 Lemma 6.6, same assertion). At base b=2^lambda there are s=poly(lambda) pieces K_e,
whose sum is the matching equality tensor. Every K_e has two integral
factorizations across cuts A=12|34 and B=13|24 with intermediate
label counts r_eA,r_eB such that

  log_b(r_eA)+log_b(r_eB) <= 2 sqrt(2)+o(1).

Delete zero pieces and cap each rank at b^2. In each factorization,
the two coefficient factors F_e on the two sides are *three-tensors*
of format b,b,r_eJ. The first two indices are the half-edge labels
of the removed matching, and the third is the common factorization
label. The exact identities hold over every field after specialization.

For cut A, the local table on 1,2, indexed by retained edges 13,24
with labels a,b' and intermediate label l, is

  U(a,b',l)=sum_(k,x,y) X1(k,a,x) X2(k,b',y) F_e(x,y,l).

Here k is the internal edge 12. The right table is the identical
pattern on 3,4 with its own coefficient factor, and their entrywise
dot product is the contraction with matching tensor K_e. The crossed
cut B simply exchanges vertices 2 and 3. This is an exact polynomial
identity, without imposing true graph support on an individual piece.

The bilinear coefficient tensor for generating U is, after reordering
coordinates, the ordinary b-by-b matrix multiplication tensor
Kronecker-multiplied by F_e. In particular it is **not** necessary
to materialize the full b^4 pair table before contracting F_e. The
identity and its factor orientation can be checked directly on each
coefficient. The local input dimensions are b^3, and its output
dimension is b^2 r_eJ.

For any normalized trilinear spectral point phi let p,q,r be the
prices of its three unit pair wires, in the order (left input--right
input, left--output, right--output). Prices are the logarithms to base
2 of evaluations on a two-label equality wire. They belong to [0,1].
The matrix multiplication factor has log_b phi = p+q+r.
The format capacity identity, arXiv:2611.38525v1 Theorem 3.24, says
the price of an arbitrary F of logarithmic format (c,d,x) is at most
the weighted median inf_z [c dist(A,z)+d dist(B,z)+x dist(C,z)] in
the CAT(0) spectral space (Theorem 3.16, normalization preserved).

The latest sharp universal rectangular theorem, Alman--Conner--
Michałek--Vassilevska Williams,
[Hexagon 2612.05793v1, Dec22](https://hexagonmath.org/2612.05793v1)
Theorem 1.2, gives the following format-capacity upper bound
on every phi. At the budget (1,1,b0), with 1<=b0<=sqrt(2),
the circumdiameter of the triangle with sides 1,1,b0 is

      G(b0) = 2/sqrt(4-b0^2).

Thus the weighted median L=dA+dB+b0 dC at its minimizer is
at most G(b0), by the same cited format capacity identity.
Choose any a0>=b0. The triangle inequality gives dA+dB>=p,
so dC <= (L-p)/b0. Testing the budget (1,1,a0) at **this same
median point** shows

      F_phi(1,1,a0)
        <= (a0/b0)G(b0) - (a0/b0-1)p.                          (1)

This is the tilted price transfer; it does not assert equality
of maximizers of two unrelated numerical ranks. Adding the
ordinary matrix multiplication factor, the pointwise total
price is at most

      (2-a0/b0)p + q + r + (a0/b0)G(b0).

By the exact rectangular matrix multiplication exponent
([Vassilevska Williams, The exponents for rectangular matrix
multiplication are also tight, Theorem 1](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf)),
the supremum of x0 p+q+r over normalized spectral points is
at most omega(x0,1,1) by the rectangular algorithm upper bound.
The VVW theorem credits Uznański and Amanov--van den Berg--Zuiddam
for the upper; we do not need its matching lower. Choose rational a0=99/70>sqrt(2), b0=7/6 and
x0=2-a0/b0=193/245>1/2. Then

      omega(x0,1,1)+(a0/b0)G(b0)
      = 1+x0+1/(4x0) + (297/245)*12/sqrt(95)
      < 1799/500.

The last strict inequality follows by clearing positive denominators
and squaring once (Section 3). The expression is about 3.597597,
not a rounded numerical optimization. Since X is at most a0,
its format price is at most that for (1,1,a0), by monotonicity. The sharper 3.598 bound assumes Theorem 1.2 of the Dec22 preprint.

This is why the **same** phi on the two tensor factors matters:
the new sharp rectangular format theorem also gives a simpler
3.6643 separate bound (9/4+sqrt(2)), but it does not by itself
give the stronger combined compiler exponent.

## 2. Tensor powers, choosing the cut after the piece sequence

Fix a sufficiently large base b, whose size is independent of the
final n. Raise the matching identity to its h-th Kronecker power
(n=b^h) and expand over all s^h words of pieces. This is exact; it
does not require any circuit-complexity submultiplicativity for the
original quartic. For each word choose A or B with average
x=h^-1 sum_i log_b r_ei,J <= sqrt(2)+o_b(1).
The product factorization is then across this one *common* cut;
both side factors are Kronecker products, with the same intermediate
dimension product. Other graph edges factor naturally by digits.
For every phi and a common auxiliary site z, the sum of the h
format-capacity upper bounds for either side is at most the price
of the star at that site with weights (h,h,hx); now minimize over
z. Thus their combined price per factor along with the h MM copies
is bounded by the tilted transfer in Section 1 with a0=99/70.
This proves the upper 1799/500 whenever x<=99/70. The latter rational bound is
strictly larger than sqrt(2), so choose b large enough with a margin
for subsequent rounding. This argument also applies if one or both
particular factors are nonconcise, since their format is an upper
bound. Strassen's spectrum formula for asymptotic rank makes (1)
a uniform asymptotic rank bound for each fixed product of pieces.

**Finite-word implementation.** We need actual circuits, uniformly
over the exponentially many words, not only a rank bound for the
fixed product tensor of each word. The alphabet and two cuts are
fixed once b is fixed. For an arbitrarily fine rational mesh choose
an integer L, round every empirical multiplicity n_e/h upward to
m_e/L with m_e=ceil(L n_e/h). Then sum m_e lies between L and L+s;
these are finitely many integer block types and
sum m_e log_b(r_eJ)/sum m_e differs from the original x by
O(s/L). Choose the mesh so all used rounded types still satisfy
99/70. Each word's product tensor is a restriction of the
ceil(h/L)-th power of its rounded fixed block (permute factors,
contract each extra nonzero factor onto one nonzero scalar, and
normalize). All factors used for a nonzero summand are nonzero.
Extra factors can be restricted at no greater than the padded
mode-dimension cost. The rounded block has asymptotic rank at most
b^(3.598 sum m_e) by the same argument. For every fixed positive
slack and this finite list of blocks, choose a fixed rank
decomposition of a sufficiently large power of each block, and
tensor that decomposition recursively, directly padding its final
bounded residual factor. Standard Kronecker transforms apply the
fixed rank encoders and decoders in O(j max(rank,mode_sizes)^j)
operations for j repetitions (up to a fixed block-dependent
constant). The input mode dimensions of a rounded block are
b^(3 sum m_e), and its output dimension is at most
b^((2+99/70) sum m_e), both strictly smaller than the rank budget.
This constructs exact division-free bilinear circuits for the
two whole side tables at cost n^(3.598+O(s/L)+slack), uniformly
over all words. The final dot product is smaller, and additions
across the words cost no more than those circuits.

Finally choose b so log_b(s) is arbitrarily small, mesh L large,
and the fixed powers with arbitrarily small slack in that order.
There are s^h=n^log_b(s) words; summing their exact outputs therefore
gives n^(3.598+epsilon) work for every fixed epsilon>0. General n
is padded to the next b power, a constant multiplicative factor.
This proves an existence (nonuniform, exact field-arithmetic) upper
bound. It does not claim uniform training, low preprocessing,
bounded integer constants, or efficient construction of the
finite rank decompositions.

## 3. Exact analytic numerical certificate

The constants are rational except one square root. Set
t=1799/500-(1+193/245+245/772). The attached verify.py asserts
t>0 and 95 t^2 > (12*297/245)^2 using exact fractions.
This is the whole numerical inequality. The strict comparison in this section is purely rational; it does not verify the cited general rank or spectral-geometry theorems.

## 4. Every fourth-order coefficient tensor and weighted extension

The universal star preparation and circuit restriction compiler of [Zhou, arXiv:2611.38525v3](https://arxiv.org/html/2611.38525v3), Theorems 5.12 and 6.11–6.12, give
for every fixed four-tensor T with all four mode dimensions <=m

       asymptotic circuit complexity(T) <= m^(3.598/2).

For clarity this means the infimum growth exponent of arithmetic
circuits for the multilinear polynomial of T^(Kronecker h) as
h increases, not a uniform bound for an explicitly presented
arbitrary m^4 entry table with no preprocessing. One can also
prove the corollary directly: T^4 (four Kronecker factors) is a
restriction of the unit K4 with pair label dimension m^2. For
each original factor choose one different preparation center,
send labels of size m to its three leaves, and at its center
apply the coefficient table. Each pair gets two m-label wires
overall. Power the restriction factorwise to apply its linear
maps efficiently. Their mode-size exponents after taking the
fourth root are at most 3/2 (strictly smaller than 1.799);
the K4 circuit exponent gives 3.598/2=1.799.
The comparator in arXiv:2611.38525v3, equation (39), is 2-23/240000. This is a genuine
general-format arithmetic improvement, not a tensor-rank claim.

For the weighted statement below we use the elementary CAT(0) barycenter estimate.
The allowed price region is the necessary Zhou quadratic inequality

  4(p AB + q AC + r BC) <= (A+B+C)^2   (all A,B,C>=0),           (2)

together with p,q,r in [0,1]. Here A,B,C in (2) are real scalar
weights, not matrix banks. The weighted median at any weights
(c,d,x) is bounded as follows (assuming they are not all zero).

The weighted median is bounded above by
sqrt(cd p^2 + cx q^2 + dx r^2).
Indeed let z_0 minimize the weighted sum of squared distances to the
three sites (the standard CAT(0) barycenter). Put W=c+d+x>0.
The CAT(0) squared-distance inequality along a geodesic from z_0
to any z implies the variance inequality

  sum_i w_i dist(x_i,z)^2 >= sum_i w_i dist(x_i,z_0)^2
                                      + W dist(z,z_0)^2.

For completeness, divide the strong convexity inequality on the
geodesic at fraction t by t after using minimality, and let t tend
to zero. Existence follows as usual by strong convexity on midpoint
minimizing sequences and completeness. Average the displayed
inequality at z=x_j with weights w_j/W. It yields
W sum_i w_i dist(x_i,z_0)^2 <= sum_(i<j) w_i w_j dist(x_i,x_j)^2.
Weighted Cauchy--Schwarz gives the claimed median bound. Zero weights
can be omitted; if all vanish the price is zero.


For a weighted K4 choose
any matching to replace, with edge logs c,d. Let a given surviving
pair of vertices have internal edge width u, other surviving
half-edge widths a,b on its two vertices, and replaced half-edge
widths c,d respectively (interchange c,d as required by the
actual endpoints). For intermediate factor label log x define

   P(u,a,b;c,d,x) =
   max { u+a+c, u+b+d, a+b+x,
         sup_(p,q,r satisfying (2) and in [0,1]^3)
           [u p + a q + b r + sqrt(cd p^2+cx q^2+dx r^2)] }.

The first three entries account for ambient coordinate work.
For either candidate cut J, let H_J(x) be the maximum of the
two P values for its two vertex pairs. In arXiv:2612.31998v1
Lemma 2.3, the unequal-width integral crossing polynomial has
simultaneous factorization logs x_e,y_e across the two foreign
cuts satisfying x_e^2+y_e^2 <= 2(c^2+d^2)+o(1).
Use all polynomial coefficients (the expansion whose zero and
infinity ranks are bounded) and fixed large base alphabets.
After averaging per word, the two log budgets (x,y) remain in
this disk by convexity; they may also be clipped at c+d.
There is no need to assert rank multiplicativity for the
quartic. The previous pair table and common median proof,
with weights c,d and retained triangle widths u,a,b, proves

      circuit exponent(weighted K4) <=
      max_{0<=x,y<=c+d, x^2+y^2<=2(c^2+d^2)}
                       min(H_A(x), H_B(y)).

This may be minimized over the three choices of matching,
and combined with the usual contraction-tree upper bounds.
Real weights follow by rational padding and continuity; zero
weights can first be padded positive and then approached from
above. The unit theorem above uses the stronger tilted median transfer.
For any weighted case it is also possible to substitute the analogous
transfer using the Dec22 sharp rectangular format law and any
nonnegative comparison weights, subtracting pair-distance charges
permitted by the triangle inequality. No exact weighted optimum is
claimed.

## 5. A general four-way tree compiler

Let a fixed graph with nonnegative edge log-widths be given, its
input arrays independent at its vertices. Take any tree whose leaves
are the original vertices, with internal degrees at most four.
For an internal node the incident tree branches partition all graph
vertices into at most four groups. Form the weighted quotient
network on these groups, merging parallel cross-edges by multiplying
their dimensions. Every subtree has a boundary table whose axes
are precisely the graph edges crossing its tree edge. Root the
tree at any internal node. Bottom-up, update a boundary table at a
nonroot node by using the already computed child tables and a fresh
formal variable tensor on the parent boundary. The scalar contraction
of this quotient graph is the dot product of the desired message
and that synthetic parent tensor. Baur--Strassen automatic
differentiation of its division-free scalar circuit in the synthetic
parent entries gives the entire exact boundary table at constant
factor arithmetic overhead, including all coordinate writes. For
degree three the local scalar kernel is a rectangular matrix
multiplication trace; for degree four use the above weighted
tetrahedral kernel or the usual binary contraction tree, whichever
is better. At the root only the scalar value is needed. There are a
fixed number of nodes; the sum of their costs is controlled by the
largest exponent and input/output mode sizes. Thus one may optimize
the weighted cost over **four-way rather than only binary contraction
trees**. The kernel is applicable to arbitrary four-way separators,
not merely graphs built from disjoint tetrahedra.

For instance, if all weights at each node's quotient are nonnegative
integers of weighted degree at most 3 at each vertex, the exponent
is at most 3.598 (with arbitrarily small fixed slack). If no edge
exceeds one, the four-node quotient restricts from unit K4.
If an edge has weight at least two, each of its ends has total
remaining width at most one. Contract its two vertices first, using
a rectangular product with inner width 2 or 3 and outer widths at
most one; that costs exponent at most 25/8 or 3, respectively.
The remaining triangle has incident sum at the merged vertex at
most two, and the other incident sums at most three. With integer
weights it has exponent at most 25/8, or a zero-edge flat exponent
at most three. To see the first assertion, if all three widths are
positive the two edges at the merged vertex must be 1,1, and the
third is 1 or 2. Thus the four-way local bound covers the
whole stated class. This is only an upper, not a classification
of optimal graph decompositions.

## Dependencies and prior gate

The strongest baseline is the written proof Proposition 38,
Wang--Cao--Li--Gao, [Three-Block Bounds for the Asymptotic Rank
of Weighted Graph Tensors](https://arxiv.org/abs/2611.37796),
not just the older naive exponent 4. It obtains a tiny strict
improvement using Fischer's exact swap identity. The cited
crossing pieces and spectral geometry are the late unrefereed
[Asymptotic Spectral Geometry and the Complexity of Tensors,
v1](https://arxiv.org/html/2611.38525v1), Lemma 6.7 and
Theorems 3.16, 3.24, 6.12 (in the canonical v1 numbering;
the same points in v3 are Theorems 3.15, 3.23, 6.12). Its cross-grid recursion enumerates
pair tables and proves a general large-order bound, but its
order-four discussion credits Proposition 38 rather than the present pair-table compilation. The weighted simultaneous
crossing polynomial is [Zhu--Ren--Liu, Dec19,
arXiv:2612.31998v1](https://arxiv.org/html/2612.31998v1)
Lemma 2.3. The quadratic inequality is
[Zhou, arXiv:2610.34273v3](https://arxiv.org/abs/2610.34273).
Crossing identities and Strassen's spectrum theorem are not
claimed new here. Other aggressive arXiv/GitHub/2025--26
checks specifically for tetrahedral circuit exponents and
four-mode general-format exponents found no matching stronger
upper; Dec2 Euclidean prices for tensors and graphs concerns
asymptotic rank rather than this circuit improvement. The
rank-four separated exponent of K4 remains exactly 4. The
Dec22 sharp general-format dependency is the Alman--Conner--
Michałek--Vassilevska Williams Hexagon paper linked in Section 1,
not the unrelated public arXiv identifier with the same digits.
The updated arXiv:2611.38525v3 order-four comparison (discussion
near Theorem 6.32) still credits 2-23/240000. The earlier trilinear
universal exponent bound in that source is superseded by Dec22.
The preprint dependencies mean this is not an independent proof of
those inputs. No benchmark or numerical algorithm performance claim. The exact verifier checks the rational endpoint comparison and the literal pair-table identities; the asymptotic theorem is the mathematical argument above.

## Reproduce the exact finite checks

Run `bash replay.sh` from this directory. The script checks the file manifest and compares the deterministic Python output byte-for-byte to `verified.json`. These are exact coefficient and rational arithmetic checks, not timing measurements or a formalization of the cited preprints.