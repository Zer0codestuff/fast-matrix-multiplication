# Exact nonlinear Fano ceiling when any role has at most two values

In the width-three nonlinear-selector setting of C953/C954, let
\(G=\mathbb F_2^L\), \(N=|G|\), and choose arbitrary
\(h_t:\mathbb F_2^3\to G\) linear in the three role bits for each
\(t\in G\). Write \(Z_b(t)=t+h_t(b)\) and
\(S_b=\operatorname{im} Z_b\) for the seven nonzero b.
If **any** \(S_a\) has at most two values, then
\[
                        \prod_{b\ne0}|S_b|\ge N^3 .
\]
This holds in every dimension, with no small-doubling or affine-in-t
assumption, and without an injectivity assumption on the selectors.
It is not the unrestricted nonlinear ceiling, nor a tensor-rank bound.

Translate all roles by subtracting \(h_0(b)\) (a linear function of
b), so all role sets include zero. If \(S_a=\{0\}\), the other
six roles pair into three pairs \(\{b,b+a\}\), each sum equal to t.
Each support-size product is therefore at least N, giving the result.

Suppose \(S_a=\{0,u\}\) with \(u\ne0\). Let
\(\pi:G\to G/\{0,u\}\) and put \(M=N/2\). Choose representatives
\(b,c,b+c\) of the three nontrivial role cosets modulo a.
For quotient type \(q\) and pair i, let \(n_i(q)\) be the number of
ordered candidate pairs in the product of those two full support sets
whose sum projects to q. Every such fiber has size at least one
as the actual pair sum is \(t+Z_a(t)\).
Write \(x_i(q)=n_i(q)-1\ge0\), so
\[
        |S_{b_i}||S_{b_i+a}|=
           M\left(1+\mathbb E_q x_i(q)\right).
\]

Fix q and consider its two distinct lifts t and \(t+u\). In the three
pairs, at least one ordered tuple changes between these lifts:
the sum of the three representative values is t (the roles
\(b,c,b+c\) sum to zero), so its value must change by u.
If at least **two** ordered tuples change, the corresponding
two \(x_i(q)\) are at least 1 each. If exactly one tuple changes,
the other two unchanged pairs force the *full* common sum
\(t+Z_a(t)\) of the three pairs to remain the same. In the changing
pair, its representative changes by u because the other two
representatives do not change; its partner then also changes by
u since their sum is fixed. Each support therefore contains both
distinct lifts of its respective quotient coordinate. Their
Cartesian product contributes **four** ordered candidates in the
same quotient fiber, giving \(x_i(q)\ge3\) in this case.
Consequently every vector \(x(q)\) dominates a coordinate permutation
of either \((1,1,0)\) or \((3,0,0)\). This product at each such
minimal pattern is \(\prod_i(1+x_i)=4\). By monotonicity and
concavity of \(\log(1+x)\), equivalently by the arithmetic-geometric
mean inequality on each coordinate,
\[
 \prod_{i=1}^3(1+\mathbb E_q x_i(q))
       \ \ge\ \exp(\mathbb E_q\sum_i\log(1+x_i(q)))\ \ge\ 4 .
\]
Multiplying the three support products and \(|S_a|=2\) gives
\(2M^3\cdot4=N^3\).

This strengthens the earlier unrestricted entropy bound specifically
at two-point roles: the generic estimate there lost a factor two
(\(\prod|S_b|\ge N^3/|S_a|\)). It also removes all candidate violating
support-size profiles with minimum cap two from any finite search,
not merely the already known singleton case.

## Three values: a strict strengthening

If some role set has **exactly three** elements, then in fact
\(\prod_{b\ne0}|S_b|\) is at least
\((81/64)N^3\). Normalize it to \(\{0,u,v\}\) and put
\(H=\langle u,v\rangle\), a four-element plane. Work over
one quotient type \(q\) in \(G/H\). The four lifts of q use at
least two different common pair sums \(U=t+Z_a(t)\)
(otherwise the four different t would require four values of
\(Z_a\)). Define the three candidate pair counts \(n_i(q)\) as
before, now with quotient by H. Each is at least two.

The local claim is \(n_1(q)n_2(q)n_3(q)\ge27\). It is automatic
if all three counts are at least 3. Otherwise reorder to make
\(n_1=2\). There are then exactly two groups of lifts, according
to their distinct U values, and the first pair is constant
within each group. Within same U, two tuples of another pair
with distinct representatives in the *same* H-coset force
at least four candidates from that single quotient rectangle:
both role supports have two such representatives and all
four products project to q. Thus when \(n_2\le3\), any changes
of the second pair within an U group must change its
representative's quotient. A change of quotient of pair 2
also changes the quotient of pair 3, since that of T is fixed
and pair 1 is constant within the group.

* If the second pair is constant in both groups, the third
  pair's representative changes exactly with T inside each
  group. For group sizes (3,1), its three representatives in
  the common quotient force at least nine candidates.
  For group sizes (2,2), the two T pairs in the common
  four-point plane have the same direction \(v_0\ne0\).
  The two observed third-pair representative sets are
  translates of the same two-element line \(\{0,v_0\}\)
  and likewise their partner sets. Different representative
  quotient fibers contribute at least \(4+4\). In the
  same fiber both unions have sizes 2 or 4. For both to
  have size 2 would require the two U values to differ by
  \(v_0\). But that would make the two \(Z_a=T+U\) sets
  different parallel lines (the two original T-pairs are
  different parallel lines), requiring all four values of
  \(Z_a\), contradiction. Thus again \(n_3\ge8\).
  In particular this covers \(n_2=2\), for which the second
  pair cannot vary within either group.

* If \(n_2=3\) and this pair varies within any group, it can do
  so in just one group (at least one candidate for the other
  group), and uses exactly two tuples in the varying group.
  If that group has three lifts, two share the same second
  tuple; their third-pair change is within one quotient fiber
  (with two distinct T values), forcing four candidates there.
  The third lift uses the other second tuple and hence a
  different third-pair quotient, adding at least one.
  Otherwise the group where the second pair is constant has at
  least two lifts: it forces four candidates in one third-pair
  fiber, and the varying group uses two quotient fibers, at
  least one of which adds another candidate. In both cases
  \(n_3\ge5\).

* When \(n_2\ge4\), \(n_3\ge n_2\) by ordering, giving product
  at least 32. The previous cases give at least 30 or 32,
  completing the local claim.

Jensen now gives
\(\prod_{b\ne0} |S_b|\ge3(N/4)^3\cdot27=(81/64)N^3\).
A separate finite validation enumerates all feasible triples
of quotient partitions of the four lifts (linear feasibility
among only six abstract quotient vectors), then all two-bit
local values. The code fano_small_role_local_coset.cpp finds 852
quotient-pattern contexts and minima 32/27/8 with role allowed
sizes 2/3/4 respectively inside this four-lift setup.
The size-four value is only a local obstruction to extending
this proof naively; it is not a global selector counterexample.

## A size-four affine-plane subcase at \(N=32\)

Suppose \(G=\mathbb F_2^5\), all seven support sets have size exactly
four, and some \(S_a\), normalized to contain zero, is a two-dimensional
subspace H. Then this profile is impossible. In each of the eight
quotient cosets of H the same local setup of four lifts applies,
but now all four a-role values are allowed. The finite local
certificate below finds minimum product \(8\), and equality is
only the pattern \((2,2,2)\) (its Pareto-minimal count profiles are
\((1,1,16),(1,2,8),(1,3,6),(1,4,4),(2,2,2)\)).
For each pair \(i\) the mean count is \((4\cdot4)/8=2\);
Jensen and the local certificate force equality everywhere, hence
each count is 2 on every quotient type.

For any quotient type q, if \(U=t+Z_a(t)\) takes two values on
its four lifts, every pair has exactly one tuple for each U
value. Then the three first representatives determine at most
two t, contradiction. U is therefore constant on these four
lifts. In a pair, two distinct used tuples must lie in
different quotient-representative fibers: otherwise, because
they have the same U, the Cartesian candidate set in one fiber
would have at least four entries. Switching between two used
tuples therefore changes its representative projection by a
nonzero vector. In order that all four t lifts be representable,
each pair must use **both** tuples: with at most two varying
pairs, their nonzero projected increments constrain even the
two-choice product to at most two assignments giving q.
Thus both candidates in each pair are used at each q, and
both yield the same full U. For the six non-a supports this
also excludes any two elements in the same H-coset (pair one
such fiber with any single element in the partner support:
it contributes two candidates with the same representative
quotient, contrary to what was just shown).

For each pair of 4-sets \(A,B\), their sum set is consequently
the same 8-element set \(U=\{U(q)\}\), with exactly two
representations for each sum. Two 4-element sets containing zero
are either affine planes or affinely independent simplexes.
Both cannot be simplexes here: each simplex has six distinct
nonzero differences, any one arising from a unique unordered
pair. Each common difference contributes exactly two separate
sum collisions. Thus with eight two-representation sums there
would be exactly four common differences. If the two simplex
spans differ, their intersection is at most a plane (at most
three nonzero differences); if their spans coincide, their
two 6-subsets of the same seven nonzero directions meet in at
least five. Neither yields four.

Therefore at least one member of each pair is a plane. Its
sum with the other set is the union of exactly two of its
cosets, hence U is an affine 3-flat (indeed a linear subspace
because the normalization includes zero in both supports).
Since both paired support sets contain zero, all six lie
inside U. But three representatives from a Fano line must
sum to every t, which cannot hold in a proper linear subspace.

This only excludes the specific equal-cap profile with a plane
role, not the general \(G=\mathbb F_2^5\) case. It uses the above
852-context exact local certificate at size 4, not a purported
general real-entropy inequality.
