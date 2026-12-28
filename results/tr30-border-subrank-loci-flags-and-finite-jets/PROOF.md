# Dimension of border subrank loci via flags and finite jets

Research note for TR-30, 28 December 2026. All dimensions are affine.
Throughout, F is algebraically closed of arbitrary characteristic, k >= 3,
1 <= r <= min n_i, N = product n_i, d_i = n_i - r and D = sum d_i.
Write I for the k-way diagonal unit of size r, W for the space of
r by ... by r tensors and V for the space of format (n_i).
Let X consist of those T in V for which I belongs to the Zariski closure
of the image under all tuples of linear maps to the r-dimensional factors.
Dimension means dimension of the closure. Define

    f = k binom(r,2)
    c = sum_{a=1}^r a^(k-1) - r - f.

## Results and scope

1. The codimension of X in V is at least max(0,c-rD). In equal format
   n_i = r the codimension is exactly c. The proof identifies the optimum
   over flags, including flags with ties, by specialization to the diagonal
   stabilizer and a cyclic packing on each alphabet. For k = 3 this gives
   c = r(r-1)(r-2)/3.
2. Equality holds in the codimension bound also in each of these ranges.

   * k = 3 and r >= D+8, allowing every d_i to be positive.
   * k >= 4 and max d_i <= a^(k-3)(r-2-a) for some integer 1 <= a <= r-3.
   * Only one d_i is nonzero, of size d, and either
     d <= r^(k-2)-1-(k-2)(r-1) or d >= sum_{i=1}^r i^(k-2)-2r+1.
     In the latter range X is dense. For k = 3 the first range extends to
     d <= r-2. In particular for fixed k and one growing mode the sufficient
     threshold for density has leading term r^(k-1)/(k-1).
   * k = 3 and r <= 3, or k = 4 and r <= 2, for all formats.
   * k = 3 with n_1 = n_2 = n_3 = n and r <= 10, for every n >= r.
     In particular the generic border subrank for n <= 20 is
     floor(sqrt(9n+7))-3 over every algebraically closed field.

   Section 5 gives an additional interpolating bound.
3. Section 6 gives an exact all-format function of the integers and the
   characteristic. It is a finite maximum over bounded weights with tests
   on coefficients of integer determinants. It uses higher coefficients of
   restrictions, which the common-limit condition alone discards. It is
   enormously expensive. It supplies neither a simple closed form in the
   remaining ranges nor a proof that all characteristics always agree.
   For fixed format it gives a finite explicit set of possible exceptional
   primes and a test at each. Section 7 compares with the published upper
   bound. The numerical bound as printed is always strictly loose.

## 1. A finite lifting criterion

We give details to control uniformity, including over countable fields.
We use basic algebraic geometry in its usual forms, including the dimension
and fiber theorems, projective properness, normalization of curves, the
Hilbert polynomial definition of degree, and the Nullstellensatz.
No separability assumption on an orbit map is needed.

Put m = r sum n_i and B = (k+1)^m. A weight array b consists of k rows
of r nondecreasing integers, each entry in [-B,(k-1)B]. On words
x in [r]^k put w(x) = sum_i b_{i,x_i}. For a coefficient indexed by a
word with w <= 0 write h(x) = -w(x). Take k matrices R_i(t) of size
r by n_i with polynomial entries through degree kB, each of full row
rank at 0. Put P(t) = (tensor product of the R_i(t)) T. Take also
S = (tensor product of the A_i) I with all A_i invertible of size r.
For fixed weights impose exactly the following coefficient tests.

    w(x) > 0     S_x = 0
    w(x) <= 0    [t^l]P_x = 0 for 0 <= l < h(x)
                 [t^h(x)]P_x = S_x.                              (1)

Then T belongs to X if and only if (1) is feasible for at least one array.
For sufficiency scale the rows of R_i by the indicated powers of t, then
multiply on the left by the inverse A_i. The result on T is regular at
zero and specializes to I. Polynomial relations on the image persist
under this specialization.

For necessity fix T and write p for its restriction map on affine m-space.
Take the graph closure Y in P^m times P^(r^k), with the Segre embedding.
It is irreducible of dimension m. Its degree is at most B. Indeed its
parametrization in the embedding uses forms of degree k+1 after
homogenization. Substitution injects degree u of its homogeneous coordinate
ring into forms of degree (k+1)u in m+1 variables, giving this bound by
the leading Hilbert coefficient. Properness supplies a point y above I.
On the original affine graph there is nothing to prove if I is attained,
since the maps then have full row rank by the mode ranks of I.

Otherwise take a projective irreducible curve through y meeting the affine
graph and of degree at most B. To see existence, cut successively through
y by general hyperplanes. At each step avoid containing any positive
dimensional component of either the current variety or its boundary.
All components of the variety drop one dimension, the boundary becomes
at most zero dimensional by the last cut, and a curve component through y
works. The sum of the component degrees cannot increase at each cut,
by the hyperplane section Hilbert polynomial (multiplicities only increase
the count). On a branch above y on the normalization use a local parameter
t. The affine input coordinates are ratios of Segre coordinates with
common denominator the product of the two homogenizing coordinates.
The denominator is a nonzero hyperplane section on the curve, so its
order on this branch is at most the degree. Thus the input matrices L_i
over F((t)) have poles of order at most B, and their output specializes
to I. Each has full row rank over F((t)), by a nonzero minor of the
corresponding output flattening at zero.

Row and column reduction over the power series discrete valuation ring
gives L_i = U_i diag(t^b) R_i with U_i invertible over the ring and
R_i of full row rank at zero. Indeed, after clearing poles choose a
least-valuation entry, make its unit factor one and use divisibility to
clear its row and column, then repeat. Restore the poles afterward.
Every b is at least -B. Removing the U_i leaves limit S with A_i = U_i(0)^(-1).
An entry b greater than (k-1)B would make that entire output slice vanish
at zero, contrary to the mode ranks of S. This proves the claimed finite
range. No coefficient beyond kB can enter (1), proving necessity.

In particular X is a finite union of constructible images. Also, writing
Q = (tensor product R_i(0)) T and subscripts for weight projections,

    Q_{<0} = 0,    S_{>0} = 0,    Q_0 = S_0.                       (2)

The common-limit test (2) is used only for upper bounds on dimension.

## 2. A flag upper bound with a tangent correction

Fix b. Write G = product GL_r, O = G I, p = number of positive words,
and u = sum over modes of the numbers of pairs of indices with strictly
different weights, counted once. Put Z = O intersect W_{<=0}.
If Z is empty this array contributes nothing. Let M_S be the tangent
space of O at S. At I the infinitesimal action spans precisely the words
in E, where E consists of constant words and words with all but one
letter equal. Indeed every matrix unit replaces one letter of a constant
word. All nonconstant replacements are distinct since k >= 3. Thus
|E| = r+2f. The diagonal stabilizer H, consisting of entries z_ia with
product_i z_ia = 1 for each a, has dimension (k-1)r. The orbit dimension
is at most kr^2-(k-1)r = |E|, and at least the rank just computed.
Here and below rank at a smooth source bounds image dimension from below,
since a nonzero minor stays nonzero generically and the image closure
has a dense smooth locus. The orbit is smooth by homogeneity over a
perfect field. Consequently M_I is exactly the coordinate space on E,
and M_{gI} = g M_I. The full stabilizer has identity component H as a
reduced group by the dimension equality.

Let rho be the minimum over Z of the rank of M_S projected to W_{>0}.
The local tangent bound on the intersection gives dim Z <= |E|-rho,
since every tangent vector of Z lies in the kernel of this projection.
The strictly weight-lowering block unitriangular subgroup has dimension
u. It preserves Z and leaves S_0 unchanged there. Its stabilizer at S
is zero dimensional, since a conjugate of the stabilizer identity
component is diagonalizable and a unipotent diagonalizable matrix is the
identity. Hence the image of Z on weight zero has dimension at most
|E|-rho-u.

The space of Q satisfying (2) for some S has dimension at most
p+|E|-rho-u. Saturating by G costs at most u. Indeed the parabolic
preserving the flags of high weights preserves this set, since its
strictly raising part fixes the zero component of Q and the block
diagonal part acts also on S. Its coset space has dimension u, by block
matrix counting. Thus the core dimension is at most p+|E|-rho.

Here is the crucial specialization. Vary g with S = gI in Z.
For each factor consider the low-weight flag pulled back by g_i^(-1).
The corresponding subspace L = g^(-1) W_{<=0} is determined by these
flags. It is the sum, over words of weight at most zero, of the tensor
products of their low-weight flag steps. It varies regularly in the
Grassmannian, as is also seen in local bases adapted to the flags.
The condition I in L is closed. The rank in question equals the rank
of M_I mapping to W/L. It can only drop on specialization.

Act on the flags by a one-parameter subgroup of H whose weights in each
factor are distinct, for instance weights a in the first k-1 factors
and -(k-1)a in the last. Along this action I and M_I are preserved,
so the rank is constant off zero. Projectivity gives a limiting flag
fixed by this subgroup. Each step is then a coordinate space, since
the eigencharacters are distinct. Hence for a minimizing flag we can
take coordinate flags, amounting to independent permutations of the
weights in each mode. In that labeling the diagonal weights sum to
at most zero at every label and rho is the number of positive words in E.

Call words outside E normal. Subtracting the core dimension bound from
r^k now gives at least the number of nonpositive normal words in this
labeling. Increasing one weight per diagonal label to make its sum zero
can only decrease that number. This operation is for counting alone.
It need not preserve the original flag type.

Finally the row spaces of R_i(0) cost sum r(n_i-r) = rD parameters.
For fixed row spaces use arbitrary bases, already accounted for by the
G saturation. The projection V to W is onto with kernel dimension
N-r^k. This proves that the core codimension estimate loses at most rD.
All these counts work component by component or by the fiber dimension
inequality, and the union of weight types is finite.

## 3. Solving the core optimization

For diagonal sums zero, partition normal words by their alphabet A of
distinct labels. On each alphabet rotate the labels by a fixed full
cycle. Every orbit has |A| elements, all normal, with total weight zero,
because every position visits every label once. At least one word is
nonpositive. Exactly one has its first letter equal to the largest
letter of the word. The total number of the latter words, including
the nonnormal ones for the moment, is sum_i i^(k-1). This includes r
constant words and f single replacements. For each unordered pair of
labels there is one replacement raising the first letter and k-1
replacements lowering another letter. Thus the minimum is at least c.

It is attained. For each label i choose a preferred position j(i).
Use weight -(k-1)k^i there and k^i at all other positions of that
label. A nonconstant word has negative weight exactly when its largest
label occurs at the preferred position of that label. Indeed, with
largest label i the leading coefficient is negative if the preferred
position is present and positive otherwise. In the first case each
missing occurrence contributes at most k^(i-1) in place of k^i.
In the second case each smaller label a < i has at most one preferred
position, so the total negative lower contribution has magnitude at most
sum_{a=1}^{i-1} (k-1)k^a = k^i - k < k^i. No nonconstant tie occurs.
Each rotation orbit has exactly one negative word, including for
variable preferences. Exactly f single replacements are negative,
one per unordered pair in each mode, since weights within a mode
are distinct.

For any strict diagonal-sum-zero weights, take arbitrary positive
core entries added to I and arbitrary entries outside the core.
Projection followed by weight scaling tends to I. Act on this family
by the product of the GL_{n_i}. At I the free coordinates, the r
diagonal directions and the negative single replacements give a
coordinate minor of determinant one. Thus in square format the bound
is exact. More generally the dimension from this construction before
using projection directions is N-c for the preferred-position weights.

In fact for any strict array (distinct weights per mode and no
nonconstant zero words) with diagonal sums zero, the square saturation
of I plus its positive space has exactly the dimension given by this
minor. It is also bounded above by p+r+f since allowing all diagonal
entries and positive entries gives a space preserved by the raising
Borel, with flag dimension f. So a strict array is extremal precisely
when each normal rotation orbit contains one negative word. Ties in
the general upper bound cannot improve this optimum.

## 4. Rectangular constructions

Work modulo the free entries outside the core and the positive core
entries. The remaining rows are precisely the diagonal and negative
words. For a chosen core I+P with P positive, take r diagonal columns
and one matrix unit per strictly lowering change of a letter. Their
entries on I give the r+f coordinate pivots. A lowering column on P
only produces words of strictly higher weight than its pivot, so
these columns remain independent by triangularity.

For each extra label in mode j the entries with that label and all other
labels in the core form an arbitrary array B on the other positions,
called a tail below. Replacing this extra label by i contributes a
column with B inserted at letter i of mode j. We can choose all such
tails independently. A gain of l independent columns modulo the previous
ones gives codimension at most c-l by the differential bound in Section 2.

### At least four modes

Set m = r-1 locally and prefer position 2 up to m and position 1 at r.
Split [r-2] into low and high sets of sizes a and r-2-a. Each tail
will be supported with value one at a single tuple, giving a line of r
rows as the missing index varies. Use these choices.

* For mode 1 fix position 2 at m, position 4 high, all other fixed
  positions low.
* For mode j >= 2 fix position 1 at r, the cyclic successor of j in
  (2,...,k) high, and all other fixed positions low.

Each mode has a^(k-3)(r-2-a) choices. Every line is negative by the
preferred-position rule, including when a mode 1 line reaches r.
The fixed letters include three distinct values, so every row is normal.
Lines in a single direction are disjoint. A mode 1 line differs from a
mode 2 line at position 3 and from all other directions at position 2.
Among two distinct directions in the cycle, at least one successor is
fixed low by the other direction, since the cycle has length at least
three. Thus all selected lines are disjoint. Take P = 0 to obtain rD
independent coordinate columns.

### Three modes with all three sizes allowed to vary

Put m = r-3, prefer position 2 through m and position 1 above m.
Write x,y,z for d_1,d_2,d_3. Inside [m-2] take disjoint sets C,K,J
of sizes x+1,y+1,z+1, possible since r >= D+8. Fix a in J.
For a set L of size d+1 choose one distinguished element l and
use the d vectors e_i + e_l for i in L other than l. After deletion
of any one coordinate these columns are independent, by expansion
along their private rows and then the remaining row. This works also
in characteristic two. Use the following tails, one per vector.

* Mode 1 places the vectors on positions (m,c) for c in C.
* Mode 2 places the vectors on positions (r,c) for c in K.
* Mode 3 places the same vector on both (r,j) and (r-1,j) for j in J.

Give P entry one at precisely

    (a,m-1,m),   (r-2,m-1,r),   (r-2,r,m-1).

All are positive. Consider a vanishing linear combination of the
columns. The following normal rows are negative and receive no lowering
contribution from P. This follows by comparing coordinates, since no
listed row is within one change of a displayed positive word.

* At (i,m,c) for i different from m and c in C other than i, only
  the mode 1 tails for index i contribute. Thus their coefficients vanish.
* At (r-1,j,b) for b in K and j in J only mode 3 tails for b contribute.
  At (r,j,b) for b outside K other than r and j in J other than b,
  again only mode 3 tails for b contribute. This kills every mode 3
  coefficient except those for r.
* At (r,i,c) for i different from r and c in K other than i,
  mode 3 contributions have now vanished. Only mode 2 remains,
  killing its coefficients for i.

The deletion property was used separately for each inserted letter.
The remaining tail coefficients are those for m in mode 1 and r in
modes 2 and 3. Read the following pairs of rows, with c in C, b in K,
j in J respectively.

    (a,m-1,c)       (m,m,c)
    (r-2,m-1,b)     (r,r,b)
    (r-2,j,m-1)     (r,j,r)

Each left row is negative normal, untouched by the remaining tails.
The only contribution is from the indicated positive word by changing
respectively the third letter m to c, the third letter r to b, or the
second letter r to j. Thus those lowering coefficients vanish. Each
right row is the corresponding pivot from I and has no contribution
from P, by Hamming distance. It forces the remaining tail vector to
vanish. The base columns are independent as already shown. This proves
the full gain rD.

## 5. One growing mode and small cases

Permute to mode 2 and always prefer position 1. Among the c negative
normal words the number with second letter b is

    h_b = sum_{i=b}^r i^(k-2) - 1 - 2(r-b) - (k-2)(b-1).

Indeed the first letter i is maximal. Remove one constant, r-b
replacements in each of the first and second positions, and b-1
per remaining position. Consecutive differences h_b-h_{b+1} are
b^(k-2)+k-4 >= 0. With P = 0 use generic tails. Modulo the base
columns the matrix splits by b, each block a submatrix of the same
generic matrix on all tails, of size h_b by d. Each block has rank
min(h_b,d) simultaneously, since finitely many nonzero minor polynomials
have nonzero product over an infinite field. Hence

    max(0,c-rd) <= codim X <= sum_b max(0,h_b-d).

This proves both extreme ranges in the statement. In particular with
several growing modes any single d_j >= h_1 also suffices for density,
by taking a subformat and projecting.

For k = 3 and r >= 4 take d <= r-2. Use mode 2 tails on (r,c),
1 <= c <= d+1, with the deletion construction above. Give P value one
at (r-1,j,r) for all 1 <= j <= r-2 and zero elsewhere. The negative
normal rows (r,i,c) with i < r and c different from i see only tails
for i. This kills every inserted letter except r. For each c <= r-2
choose j <= r-2 different from c. The negative normal row (r-1,j,c)
now forces the lowering coefficient in position 3 from r to c to vanish.
The pivot (r,r,c) forces the corresponding tail coordinate to vanish.
Deleting coordinate r-1 if present leaves independent vectors. This
proves the extension. For k = 3, r <= 2 the square defect is zero.
For r = 3 it is two and h_1 = 1, giving density as soon as D >= 1.

For k = 4, r = 1 the conclusion is immediate. For r = 2 the normal
words have two of each letter and form three complementary pairs.
All eight choices of one negative per pair occur. Indeed assign zero
to letter 1 and the four weights

    (a+b+c, a-b-c, b-a-c, c-a-b)

to letter 2, where a,b,c independently equal plus or minus one.
The three pair sums involving position 1 are 2a,2b,2c as integers.
Here c in this display is a sign, independent of the defect, which
is three. With preferred position 1 we have h_1 = 2, h_2 = 1.
This handles one extra mode. For two distinct extra modes use modes
2 and 3, P = 0. In mode 2 put ones on tails (2,1,2) and (2,1,1)
in a single column array, in mode 3 put a one on (2,1,1).
These cover the three negative normal rows independently modulo
the base columns. Additional modes or labels preserve density by
projection. This establishes all the small cases listed.

### Equal three-way formats through target rank ten

Here is a computer-assisted finite step. For each r from 3 through 10
put d = n-r. The desired gain over the square construction is
min(3rd,c). It suffices to attain this at the floor and ceiling of
c/(3r). The floor case has independent columns, so deleting extra
labels and their columns works for every smaller d. At the ceiling
there is full row rank, so the resulting density persists by projection
for every larger d. A floor of zero uses Section 3.

The following table supplies exact reproducible certificates. Positions
are numbered 0,1,2 in this table and its generator only. Prefer position
1 through label r-1 and position 0 at r for r <= 8. At r = 9 prefer
position 1 through label 7 and 0 afterward. At r = 10 the preference
string in increasing label order is 0001022110.

    r   d   required minor size   seeds
    3   1          14             1
    4   1          30             1 3
    5   1          50             6 7
    5   2          55             1 2
    6   2          87             1 7 19 -1
    6   3          91             1 2 3 5 8
    7   3         133             2 3 10
    7   4         140             2 3
    8   4         188             1 2 7 15
    8   5         204             1 2 7
    9   6         279             4 7 -7
    9   7         285             1 2 -1
   10   8         385             1 2 16

Start at the absolute seed. For each bit replace the state s by
48271s modulo 2147483647 and take the parity of the new state.
Assign bits to positive normal words in lexicographic order, then
to each tail in order of mode, extra label and lexicographic pair.
All unspecified perturbation entries are zero. Use the Section 4
columns in this order, first the diagonal pivots, then lowering
changes ordered by mode, source and destination, then the inserted
columns ordered by mode, extra label and destination. The required
size is r+f+min(3rd,c).

The function equal_formats in verify.py computes a gcd of absolute
minors of the required size for each row of the table. Every gcd is
one. To specify the minors, for negative seeds first select independent
columns and pivot rows modulo two by ordinary elimination with first
available lexicographic row, then restrict the original integer matrix
to them. For all seeds scan columns in order, eliminating previously
selected pivot rows in order. Discard zero residuals and choose the
nonzero entry of smallest absolute value, breaking ties by lexicographic
row. Stop at the required size. The absolute determinant is the product
of the absolute pivots by triangular elimination. The function minor
uses primitive integer columns. For a pivot column v with pivot b,
a residual u with pivot-row entry a is replaced by (bu-av)/g where
g is the gcd of the nonzero entries of bu-av. The absolute scale is
multiplied by g/b with b positive. Thus the product uses the original
pivot magnitudes and is checked integral at each step. This also explains
why the computation is exact even where unit elimination is unavailable.
The gcd permits different witnesses in different characteristics. At
least one minor survives in each, which proves the gain.

For every n the upper bound on generic border subrank is
floor(sqrt(9n+7))-3 by solving c <= 3r(n-r) in Section 2.
For 1 <= n <= 20 this integer lies between 1 and min(n,10), so the
certified gain proves equality. Constructibility turns density at that
level and nondensity at the next into a generic value.

## 6. Exact determinant formula for arbitrary formats

This section specifies finite integer data directly from the input.
It is intended as an exact algorithmic formula, not a practical size
bound. In particular no unresolved dimension, existence of a witness
over F, or generic differential rank in positive characteristic is
an input to the formula.

For 0 <= q <= N and each b of Section 1 form the following list of
polynomials over the integers with independent formal parameters U.

* Use N variables for T, all coefficients of the k matrices R_i
  through kB and all entries of the k matrices A_i. Use n_i by r
  auxiliary matrices H_i and r by r matrices C_i of new variables.
  Include all entries of R_i(0) H_i - Id and A_i C_i - Id.
* Include (1) as polynomial differences, computing coefficients by
  ordinary convolution. Thus, for example, the coefficient at l for
  word x is the sum over input words y and nonnegative l_i summing to
  l of T_y times the product of the entries (R_i)_{x_i,y_i,l_i}.
  The entry S_x is the sum over a of the products (A_i)_{x_i,a}.
* Include q affine equations U_{s,0} + sum_y U_{s,y} T_y = 0,
  one for each 1 <= s <= q. All parameters are independent.

Write v = N + (kB+2)m + 2kr^2 for the number of variables excluding
U, and e = k+1 for a degree bound in these variables. Define

    L(0,e) = 0
    L(v,e) = 2e^2 + L(v-1,2e^2).

Construct M(b,q) whose columns are coefficient vectors of every listed
polynomial multiplied by every variable monomial of degree at most
L(v,e). Rows are all variable monomials through degree L(v,e)+e.
Write M+ for this matrix with the constant polynomial 1 appended.

For an integer polynomial matrix A define g_j(A) as the nonnegative
gcd of all integer coefficients of all j-rowed square minors, with
g_0 = 1 and gcd of zeros equal to zero. For p = 0 put R_p(A) equal to
the greatest j with g_j nonzero. For p prime take the greatest j with
g_j not divisible by p. Then the answer in characteristic p is

    dim X = max { q in [0,N] : for some b,
                     R_p(M(b,q)+) > R_p(M(b,q)) }.                (3)

In this display the plus sign means append the constant column.
In particular fix q and b. For their individual stratum this rank
inequality is exactly the test that its dimension is at least q.
Thus maximizing also identifies which weight arrays attain the maximum.
The bounds on the weights and degrees can be very wasteful. Arrays
with the same signs but different vanishing orders are deliberately
kept separate. A test solely on signs would require a further theorem.

Here is a proof of the degree cutoff used in (3). Over any algebraically
closed field, a finite system in v variables of degrees at most e with
no common zero admits an identity expressing 1 as a sum of multiples
of the equations, with each product of degree at most L(v,e).
For v = 0 or a nonzero constant equation this is immediate. Otherwise
choose a positive-degree equation F of degree s and make it monic
in the last variable z by a linear change and rescaling. This is possible
by evaluating its top form in a nonvanishing direction. Work modulo F
over the polynomial ring in the first v-1 variables, with basis
1,z,...,z^(s-1). Make a matrix of the remainders of z^a times the other
equations for 0 <= a < s. At each specialization of the first variables
these span the whole quotient, since otherwise the univariate polynomials
have a common root. Each entry has degree at most 2e, because monic
division by F does not increase total degree. Therefore its size s
minors, of degrees at most 2e^2, have no common zero. By induction they
express 1 with multipliers of degree at most L(v-1,2e^2), omitting zero
minors. The adjugate applied to the first basis vector expresses each
minor modulo F as a sum of multiples of the original equations, each
product of total degree at most (s-1)2e + (s-1)+e <= 2e^2.
The difference is a multiple of F of the same degree bound. Combining
identities gives the recursion and undoing the linear change preserves
degrees. This proves the cutoff.

Apply the cutoff over an algebraic closure of the rational function
field in U over F. The system has a solution exactly when the constant
column is outside the column span. Ranks over that field equal the gcd
tests since determinants have integer coefficients before specialization
of the characteristic. Finally a nonempty constructible subset of affine
N-space meets a generic affine plane of codimension q exactly when its
dimension is at least q. Indeed on a component of maximal dimension
take a dense open set and its projective closure. General hyperplanes
cut that closure to the expected dimension and cut both the complement
and infinity to strictly smaller dimension, or miss them. For the other
direction a general plane misses each component of dimension below q.
These statements follow by successive hyperplane sections avoiding the
finitely many components at each step. They apply over the generic
parameter field by constructibility of the incidence image. This proves
(3), with q = 0 always feasible for some array because X contains the
padded unit tensor.

For fixed format form the product of the top nonzero g_j in characteristic
zero for each M and M+ in (3). Outside the primes dividing that positive
integer the answer agrees with characteristic zero, and (3) decides the
remaining primes individually. No prime dependence is asserted. The
closed formulas in Sections 2 to 5 are independent of characteristic.

## 7. Sharpness relative to the published bound

Put s = floor(r/k). Theorem 3 of Biaggi, Chang, Draisma and Rupniewski
gives the numerical upper bound

    U = N - s^k + sum_i 2s(n_i-s) + rD + r + 2f.

Subtract the upper bound N-c+rD from Section 2. The difference is
sum_i 2s(n_i-s) + r + 2f + c - s^k, strictly positive since
sum_{a=1}^r a^(k-1) >= r^k/k >= s^k by integration.
Thus U itself is never sharp, even when it is below ambient dimension.
After clipping at N it is sharp precisely for dense X, decided by
(3) at q = N, or directly in the closed ranges. For example in square
format the gap after clipping is exactly

    c - max(0, s^k - 2ks(r-s) - r - 2f).

For fixed k and growing r its leading coefficient at r^k is
1/k - 1/k^k. This comparison concerns the published numerical bound.
The common-limit method itself reaches equality in Section 3.

## 8. Prior work and verification boundary

The [TR-30 source](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/tensor-computations/TR-30/README.md)
uses dimension of the affine closure. The ordinary generic range follows
from [Pielasa, Safranek and Shatsila, Theorem 3.7](https://arxiv.org/abs/2408.07550).
The preferred first position in three modes is the support used in
[Chang's lower bound](https://arxiv.org/abs/2208.04281). The present
argument uses a pointwise differential minor. The common-limit strategy
and the numerical comparison are based on
[Biaggi, Chang, Draisma and Rupniewski](https://arxiv.org/abs/2402.10674v2).
[Draisma's September 2026 abstract](https://www.combinatorial-synergies.de/activities/2026-09_AnnualConference/)
already announces sharp bounds in the equal-format maximal case.
The abstract does not give the formula or proof. Searches of public
arXiv, GitHub, Zenodo and conference material through 28 December 2026
did not locate a proof of the all-format statement. This is not a
priority claim, particularly for Section 3.

The accompanying Python replay checks finite instances of the packing,
the stabilizer and lowering counts, all binary four-way normal sign
chambers, the small rectangular cases and integer Jacobians of the
constructions. Unit elimination gives minors of determinant plus or minus one
for the elementary constructions. Modular eliminations supply additional
checks there. The equal-format table uses exact determinant gcds.
The infinite results follow from the arguments above. The replay does
not expand the enormous general matrices in (3) or certify the abstract
algebraic geometry by computation. No simple numerical classification
of all rectangular extrema or uniform equality across all primes is claimed.
