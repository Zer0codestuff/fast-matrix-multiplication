# Sharp noncommutative crossing circuits

24 December 2026. **Conditional on the named recent primary preprints, the
exact and border circuit exponent of the ordered noncommutative crossing**
\(\sum_{i,j}a_i b_j c_i d_j\) with alphabet sizes
\(\lceil N^a\rceil,\lceil N^b\rceil\) **is exactly
\(\sqrt{a^2+b^2}\) over every fixed field.** In particular the worst
symmetric noncommutative polynomial of degree at most four, or at most five,
has exponent exactly sqrt(2), closing the gap to the Nov27 kernel-checked
5/3 upper. The same holds for the row-ordered 4- and 5-row permanent.
In addition, all symmetric polynomials of degree at most six (including
the open ABCABC pattern) have exact circuits of size O(N^(51/25+epsilon))
for every epsilon>0. This latter bound is not asserted sharp.

We count binary additions and **ordered** multiplications, including
scalar multiplications, in the free associative algebra over a fixed
field. Inputs and constants have zero cost. No commutation of input
variables, divisions in the evaluated algebra, ordinary square matrix
multiplication exponent improvement, or measured hardware claim.
All exponent equalities mean upper with every fixed positive slack and
lower with every fixed negative slack, not zero-slack uniform big-O.

## 1. Precise imported statements and strongest comparators

* Khoruzhii, [Crossing Decomposition for Subquadratic Noncommutative
  Circuits](https://lemmata.iol.berlin/crossing-decomposition), Theorem 1
  and Corollaries 1--2, last kernel-checked revision Nov27, commit
  3c18a81cda48: exponent 5/3 for quartics, quintics, and row-ordered
  permanents with <=5 rows over every field. The article ends by
  identifying ABCABC as a new degree-six obstruction. The rank-only
  square-root bound for complex composition of sums of squares in its
  Corollary 3 is **not** a circuit bound. Hrubes 2026 exponent 1.96 in
  odd characteristic is weaker.
* Zhu, [Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted
  Partition Rank](https://arxiv.org/html/2612.31998v1), Lemma 2.3:
  for a positive pair of fixed log alphabet sizes a,b and base D,
  the equality tensor on two independent wires is an exact sum of
  s=poly(log D) integer pieces. Each nonzero piece has **both**
  factorizations across the two transversal cuts, with intermediate
  dimensions r_0,r_1 and
      (log_D r_0)^2+(log_D r_1)^2 <= 2(a^2+b^2)+o_D(1).
  This is the same F_i in both (2.5) and (2.6), not a sum of unrelated
  one-orientation terms. All bounds admit integral factorizations.
  We specialize to the field. The crossing construction and rank
  accounting themselves are imported; the new part is the evaluation
  of both factorization readers at their **joint** dimension cost.
* Alman--Conner--Michalek--Vassilevska Williams,
  [The sharp universal exponent for asymptotic tensor rank](https://hexagonmath.org/2612.05793v1),
  Dec22 2026 Theorem 1.2: if log dimensions A,B,C form a triangle,
  the universal trilinear asymptotic-rank exponent is at most the
  diameter U(A,B,C) of its smallest enclosing disk. In particular
  when C^2 >= A^2+B^2 and C is the largest side within the triangle,
  the upper is C; a format with C>=A+B has the trivial upper A+B.
  For an acute triangle U=2ABC/sqrt((A+B+C)(-A+B+C)(A-B+C)(A+B-C)).
  This is a fixed-tensor asymptotic-rank statement, not a uniform
  finite-size rank bound. Section 2 below is the needed conversion.
* Sra, [Euclidean Tensor Prices and Sharp Multiquadratic Composition
  Bounds](https://hexagonmath.org/pdf/2611.01066v1), Theorem 1.1 and
  Theorem 3.2, already proves the exact and border PT-rank
  exponent sqrt(a^2+b^2) for the corresponding identity over
  every field, conditional on its named Euclidean price and crossing
  inputs. We use its **lower** only, whose assumption is the OpenAI
  Nov24 compatible Euclidean-price theorem. The ordered-circuit
  reduction is also in Raz,
  [Exponential Lower Bounds for Non-Commutative Circuits](https://arxiv.org/html/2612.06725v1),
  Lemmas 3.1/3.2 and Theorem 1; at fixed degree its overhead is constant.
  Raz's repeated-word exponential-in-degree lower is not an upper
  or a sharp rectangular fixed-degree circuit exponent.

Fresh search through Dec24 across the exact crossing, symmetric
quartic/quintic, PT-rank, all-order universal rank, and noncommutative
circuit primary records found no stronger equal-scope circuit upper.
Liu's [Sharp exponential circuit lower bounds for the noncommutative
permanent and determinant](https://hexagonmath.org/2611.00994v1) concerns
the square n-row regime, not the fixed-four-row exponent.
Late preprints are assumptions here; no claim to independent
verification of their long external proofs.

## 2. Fixed-base reader compiler

The following observation applies to fixed tensor products of any finite
alphabet of trilinear readers. A reader is a coefficient array
F(i,j,l); we want all values
       z_l=sum_(i,j) F(i,j,l) x_i y_j
for arbitrary noncommuting x and y. A rank decomposition of F gives
       F(i,j,l)=sum_t U(i,t) V(j,t) W(l,t).
Compute x'_t=sum_i U(i,t)x_i, y'_t=sum_j V(j,t)y_j, ordered
products x'_t y'_t, then decode with W. If the decomposition is a
Kronecker product of fixed bounded-size decompositions, every linear
map is a sequence of modewise fixed matrices. For k equal blocks
the cost is O(k C max(R,d_in,d_out)^k), with fixed constant C;
intermediate grids have size <=that maximum to power k. The *transpose*
W^T costs the same, by reversing those modewise maps with transposed
matrices. Scalar coefficients commute with every algebra element;
the elements themselves never commute.

For uniformity over all words of length h in a fixed alphabet of s
nonzero readers, group by type. Fix a positive mesh 1/L and round
each multiplicity n_e/h upward to m_e/L, m_e=ceil(L n_e/h). The
finite list of block types has L<=sum m_e<=L+s. The word is a
restriction of the ceil(h/L)-th power of its rounded fixed block:
permute the factors, and specialize every extra nonzero reader at
a nonzero pure coordinate triple, rescaling one input by its inverse
in the fixed field. This is a *scalar* basis-map normalization.
No division of evaluated input elements. Mode restrictions are
coordinate injections/projections, cost at most the padded grid.
In particular its output decoder can still be applied either
forward or transposed at the stated cost. Take a fixed sufficiently
large power of each block for which a rank decomposition achieves
its asymptotic-rank bound with any desired slack, and tensor it
recursively, with bounded residual factors. Since the block list
is finite, all constants are uniform in h. If a reader has zero
output slices, their positions can be padded to a declared label
dimension. Zero coefficient pieces may simply be discarded. Rounding
the log sizes changes each by O(s/L), and block overhead tends to zero
as L increases. Thus a normalized trilinear rank cap strictly above
both the format dimensions and the sharp format bound gives exact
joint computation for all words at that cap. At equality use
arbitrarily small positive exponent slack.

## 3. Sharp weighted four-letter upper

Fix a large crossing base D and specialize its simultaneous pieces
to the given field. At base D the wire alphabets are d_a=ceil(D^a),
d_b=ceil(D^b). For final sizes d_a^h,d_b^h expand the h-th
Kronecker power of their equality tensor as a sum over s^h words.
For one word choose the common cut J minimizing
       log_D r = sum_i log_D r_(e_i,J).
By the triangle inequality in R^2 applied to the two nonnegative
log-count vectors, the average pair has squared norm at most
2(a^2+b^2)+o_D(1). Thus a smaller coordinate is at most
c=sqrt(a^2+b^2)+o_D(1). Factorization across this one cut gives
two readers of log dimensions (a+o_D(1), b+o_D(1), x), where x<=c.
Pad the label dimension to D^(h(c+small slack)) and use the sharp
trilinear format theorem: the largest side c is the hypotenuse
of the triangle with sides a,b,c. For positive slack, the triangle
is obtuse (or can use the trivial expansion past a+b), so both
reader asymptotic-rank exponents are bounded by c+slack.
Equivalently this follows by monotonicity and continuity of U. In
the type compiler, padding is done on the **fixed rounded block**
before taking powers, so padded zero slices are not used in the
nonzero-coordinate restriction of extra original readers. Formally
a rational cap c'>c is chosen first, then D and the mesh sufficiently
large that the rounded block's third leg is below D^(c' sum m_e)
and the two input legs satisfy the strict obtuse criterion.
With all reader modes bounded as well, Section 2 yields circuits
of size D^(h(c+epsilon/2)) per word for sufficiently large D.

For cut 12|34, output the dot product of the two arrays of bilinear
readers. For cut **14|23**, let F be the reader on a,d, G the
reader on b,c. It is not legal to multiply F(a,d) and G(b,c).
Instead decompose the first reader as
       F(i,l,s)=sum_t A(i,t) B(l,t) H(s,t).
Compute A^T a and B^T d separately, compute all inner G_s(b,c),
and apply **H^T** to that inner array using the transposed scalar
decoder. Return
       sum_t (A^T a)_t ((H^T G)_t) (B^T d)_t.
This is the actual ordered coefficient contraction: coefficient
of a_i b_j c_k d_l is sum_(t,s) A(i,t) G(j,k,s) H(s,t) B(l,t).
The rank decomposition and decoder are the restricted tensorized
ones of Section 2. There is no dense r-by-r decoder pass hidden
in this step.

Since log_D(s)=o_D(1), summing every piece word costs only the
remaining epsilon/2 exponent. Choose h so D^h>=N within a
constant factor, then zero-pad both physical alphabets to d_a^h,
d_b^h. Their log exponents are a,b+o_D(1) as above. This proves
the claimed all-size upper. If a or b is zero (a fixed alphabet
of bounded size), direct linear evaluation has exponent max(a,b).

## 4. Matching lower, plus the degree-five consequences

For an arbitrary circuit for the ordered four-position polynomial,
extract interval-type components at each gate. For a product, the
component on interval [i,j] is the sum of all products of adjacent
prefix and suffix interval components; constants use the empty
interval. At degree four this increases the total size by an absolute
constant, even for an originally nonhomogeneous circuit. This is
the Raz interval reduction (independent of the alphabet size).
For each ordered parse tree some gate has a consecutive interval of
length exactly two: a size-four root splits 1+3 or 2+2 or 3+1, and
a size-three subtree has a size-two child. A succinct tensor
decomposition follows by replacing all length-two gates by zero
one at a time in a fixed order. The output difference when replacing
one gate is linear in its value: the two disjoint positional children
at every product cannot both contain that interval. Hence the
difference coefficient tensor is one rank-one term across that
interval and its complement. At the end the ordered output is zero.
The only unordered cuts are 12|34 and 14|23.

Therefore an O(S) size circuit implies PT rank at most O(S) of
the identity matrix I_(d_a d_b) in the two labelled factors,
under exactly the two allowable cuts. The same implication holds
for border circuit families: apply the interval and gate extraction
over the rational/formal coefficient field, with fixed finite size,
then take the closure of the PT-rank variety. The Sra lower gives
N^(sqrt(a^2+b^2)-o(1)) in either model. This lower uses the existing
Euclidean prices, not a new independent PT-rank theorem.

For completeness, the lower's geometry: place the a wire ends at
+/-e1 and the b wire ends at +/-e2. The target price is 2(a+b)log N.
A summand rank <=N^r across either cut factors through two hubs
at +/-t z, z=(a e1 +/- b e2)/sqrt(a^2+b^2), with spokes at
the original output sites. Its price is at most
   [2(a+b)-2t sqrt(a^2+b^2)+(a+b)t^2+2tr]log N.
Group the finitely many rank summands by their two cuts before
using the ordinary-sum price inequality, giving only O(1) price
overhead. If r is smaller than the square-root norm by a fixed
positive margin, a fixed small t gives a contradiction as N grows.
The exact finite-size border version is Sra Theorem 3.2.

A symmetric noncommutative polynomial of fixed degree has one
coefficient for each equality partition of its positions. The
indicator of an exact equality pattern is an integer linear
combination of equality-only indicators by Mobius inversion on
the partition lattice, valid in every characteristic. It suffices
to evaluate the latter with independent positional readers.
Adjacent identical labels can be combined in O(N) gates.
A label appearing once can be summed in O(N) and absorbed,
in its correct order, into its adjacent positional reader.
At degrees <=5 the remaining patterns are ABAB or ABABA, or
single labels. ABAB has just been solved.

For ABABA use all left quotients of the *positional* quartic
sum a_i b_j c_i d_j. After ordering the circuit, reverse a suffix
context through every gate containing the first position. In a product
g*h only its left nonconstant factor can contain that position;
propagate the right context h*context to it. Empty intervals contribute
only scalars. At sum gates propagate the context to each child.
The accumulated context of each first-position input a_i is exactly
L_i=sum_j b_j c_i d_j. This uses O(S) operations, because the
circuit is binary and each relevant edge is traversed once.
Compute sum_i a_i L_i e_i at extra O(N) cost. The same operation
moves the first positional group to the end or the reverse by a
constant number of cyclic shifts. Thus cyclic reordering of the
**whole polynomial**, not commuting individual letters, has constant
overhead at fixed degree. Khoruzhii gives the quintic reverse pass;
the explanation here records its use at our stronger size.

The symmetric polynomial sum_(i,j) x_i x_j x_i x_j is at least as
hard as the positional quartic: substitute x_i by a 5-by-5 strictly
upper shift matrix with entries a_i,b_i,c_i,d_i in the four adjacent
positions and extract (1,5), at constant cost per original gate.
This proves the sharp worst exponent for degrees <=4 and <=5.
For the four-row ordered permanent, inclusion-exclusion for distinct
column choices has coefficient +1 on the ABAB equality-only pattern;
all other equality-only patterns evaluate in O(N). Thus it has the
same lower, exact or border. The same upper holds for the five-row
permanent by the pattern method; its lower follows by reserving one
dedicated new column for its last row and setting that row to 1
there and all other entries in its row or column to zero. These
reductions also hold for border families. No claim about fixed-row
determinants, whose signs differ.

## 5. All degree six, including explicit three-cut improvement

After singleton/adjacent reductions, a six-position pattern either
uses <=2 labels, or each of three labels occurs twice. Two-label
patterns without adjacent duplicates alternate. The only new one
is ABABAB. ABABAB has two independent labels and therefore a literal
O(N^2) evaluation, already below 51/25. All other <=2 label patterns have the same direct upper.
The five canonical three-label patterns without adjacent repeats
are
       ABACBC, ABCABC, ABCACB, ABCBAC, ABCBCA.
Cyclic shifts/reversal and renaming identify ABCACB and ABCBAC
with ABACBC. For ABACBC compute the two families
  L_j=sum_i a_i b_j c_i,    R_j=sum_k d_k e_j f_k
by left or right quotients of positional quartic crossings on
independent groups, then sum_j L_j R_j. This costs N^(sqrt(2)+epsilon).
ABCBCA wraps an inner BCBC and costs the same. Reversal of all
words is implemented by swapping each multiplication's children.
The finite partition census in the verifier checks these claims.

For ABCABC use the same fixed-base expansion on the two A,C wires
only. At the three full interval cuts after a cyclic shift by
0,1,2 positions, the relative A/C orientations are respectively
0,1,1. For a whole coefficient word let x,y be its two oriented
log bond dimensions. Then x^2+y^2<=4+o_D(1). Choose a fixed
threshold x0=93/100 and y0=1771/1000; y0^2+x0^2>4.
All estimates have a strict margin for choosing D and type rounding.

If x<=x0 use the cut ABC|ABC, retaining the third B equality wire
unchanged. Each side now has a reader from three consecutive
input arrays to the combined (s,j) output. Group its first two
physical letters into a composite array by all N^2 **ordered**
products. Then the reader, considered as a trilinear tensor, has
log format (2,1,1+x) and is the Kronecker product of fixed-base
readers (the untouched B wire is a tensor factor followed by
regrouping). Pad x to x0, use the same finite type method. The
sharp format bound is
          U(2,1,193/100) < 51/25.
The triangle is acute. The inequality is exact after clearing
positive denominators and squaring. Evaluate both side arrays and
dot them. No internal arbitrary-order contractions are used.

If x>x0 use the other A/C orientation; y<y0. In the cyclically
rotated word **B C A' B' C' A**, both A/C pairs are adjacent,
namely C A' and C' A, and the same new label s couples the two
pairs. Compute their two bilinear reader arrays jointly using
format (1,1,y0); since y0>sqrt(2), its rank exponent is at most y0.
Now apply the weighted sharp quartic theorem to
           sum_(j,s) b_j X_s b'_j Y_s,
padding the s alphabet to ceil(N^y0) if needed. Its exponent is
           sqrt(1+y0^2) < 51/25.
Restore the original positional order using the constant-overhead
cyclic quotient operation of Section 4 on the *whole expanded
circuit*, not by moving elements across factors. Again the strict
margin absorbs all o_D(1), tensorization, and type effects. Each
summand is first interpreted as an ordered polynomial on the six
original positions. The quotient pass is valid even when X and Y
are computed by shared large reader circuits. Summing the words
adds arbitrarily small exponent slack.

Thus degree <=6 uniformly has exact upper 51/25+epsilon. This
addresses the explicit ABCABC extension in Khoruzhii and beats
the straightforward unequal-alphabet grouping upper sqrt(5).
The degree-six lower remains open: the two-position balanced-cut
lower no longer controls all cuts, and the degree-four argument
must not be claimed to show sharpness here.

## 6. Reproduction scope

The standard-library replay verifies finite integral crossing
pieces on unequal small alphabets, ordered wrapping-reader
contractions using a literal arbitrary dense rank factorization and
its transposed decoder, first- and second-orientation six-position
coefficient assembly including off-support cancellation, exact
cyclic quotient reconstruction, the full degree-six pattern
census, equality-pattern inclusion-exclusion, and the rational
format/threshold inequalities. These are exact finite checks of
the structural compiler, not proofs of the named asymptotic rank
theorems. All gates in these fixtures use formal ordered
coefficients (or noncommuting symbolic words), not floating point.

