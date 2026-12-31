# Sharp incidence-poset covering deficit and all-r Cartesian chain-product dimension

## 1. Main result and direct comparator

For m>=3 let R_m be the finite poset of singleton and two-element subsets of [m], ordered by inclusion (the incidence poset of the complete graph). Let d=dim(R_m) be its Dushnik–Miller order dimension. For an integer r>=1 define C(m,r) to be the least c>=0 for which R_m has an (r,r+c)-covering in the sense of Reuter: equivalently, there are finite chains C_i (i=1,...,r+c), an order witness f=(f_i) giving x<=y iff f_i(x)<=f_i(y) for every i, and color maps gamma_i on each chain into [r], such that whenever x<=y and j in [r], there is an i with f_i(x)=f_i(y) and gamma_i(f_i(x))=j. Colors can depend arbitrarily on the chain element, not merely on i. This is purely a finite-poset theorem; no representation algorithm, computational grid layout, number of machine bits, or hardware claim.

For c>=0 define the explicit numerical function

    Phi(r,c) = max sum_{j=1}^q log_2(2^(u_j+1)-2),
               q<=r, u_j positive integers, sum_j u_j<=c,       (1)

with empty list allowed and value zero. Define D=log_2 log_2 m and

    c*(m,r)=min{c>=0: Phi(r,c)>=D}.

**Theorem.** Uniformly in every r>=1, as m->infinity,

    C(m,r)=c*(m,r)+O(log(d+2)),       D=d+O(log(d+2)).           (2)

The constant in O(.) is absolute, including when r grows arbitrarily fast compared with m. In particular

    min_{r>=1} C(m,r) = (2/log_2 6) d + O(log(d+2)).            (3)

For each fixed pair m,r, and every sufficiently large finite chain length N (which can depend on m,r), the ordinary order dimension satisfies

    dim(R_m x [N]^r) = r + c*(m,r) + O(log(d+2)).                 (4)

No claim is made for all small N, the dimension of R_m x R_m itself, or Cartesian powers of other posets. The entire (r,s)-covering method for R_m has optimal asymptotic dimension increment 2/log_2 6, even if it is allowed arbitrarily many chain coordinates, chain-element-dependent colors, and arbitrarily large absorption parameter r. This is a lower bound against all such witnesses, not only the particular matrix constructions in the prior work.

**Explicit variational evaluation.** For each fixed q<=min(r,c), take q parts of sum c as equal as possible; then maximize over q. This follows from the strict diminishing increments of a(u)=log_2(2^(u+1)-2). In particular unlimited r yields Phi=(c/2)log_2 6+O(1); no finite-boundary simplification is assumed.

**Prior comparison.** Dong and Wang, [The Kelly–Trotter conjecture and dimension of poset products](https://arxiv.org/abs/2609.31441), v1 September 25, 2026, Definition 2.1, Lemma 2.3, Proposition 3.2 and Theorem 3.3, introduced a covering-based counterexample yielding dim(R_m x R_m)<=(1+2/log_2 6)d+O(1). Their Remark 3.4 analyzes only their specific fixed-row-color binary matrix construction and leaves open whether different covering constructions improve the increment. Their Theorem 5.6 gives the precise equivalence between the existence of an (r,s)-covering and dim(Q x [N]^r)<=s for all sufficiently large finite chains; (4) uses this existing equivalence. We establish the converse sharp asymptotic barrier for the ENTIRE covering invariant and all its parameters, not a new improvement in their counterexample or a lower for R_m x R_m. We also credit their earlier characterization of Dushnik's suitable permutations and maximal intersecting families (Lemma 2.4), and the classical Erdős–Rado sunflower lemma used below. Current targeted December 2026 arXiv/GitHub/primary literature checks found no equal-scope lower or all-parameter characterization. A new arbitrary-slack proof is needed: counting color partitions globally is insufficient when s is unbounded, and the sunflower localization supplies precisely that step.

## 2. Comparison families and exact fixed-color construction

Let J_1,...,J_q be disjoint coordinate blocks of sizes k_j>=2 on a ground set I (all coordinates in these blocks), and put

    U={A subset I: 0<|A intersect J_j|<k_j for every j}.

We also allow unconstrained coordinates outside the blocks, which can occur in an upper bound. U is closed under complementation in I. Let lambda(U) be the number of inclusion-maximal intersecting subfamilies of U, where intersecting means every pair of members (including a member with itself) intersects.

For a nonempty I with U containing a nonempty set, every maximal intersecting family F contains exactly one set of each complementary pair {A,I\A}. It cannot contain both. If neither were present, maximality would give B,C in F disjoint from A and I\A respectively, hence B subset I\A and C subset A, making B intersect C empty. For the special pair empty,I (if present), I belongs to every maximal family and empty cannot. Consequently,

    lambda(U)<=2^(|U|/2).                                       (5)

Suppose a collection of vertices admits strict total orders L_i indexed by I such that for each distinct x,y,z some i places x after y and z, and for each distinct x,y the comparison set

    A_xy={i:x is after y in L_i}

belongs to U. Then for fixed x the sets A_xy form an intersecting family by the three-vertex condition (they are nonempty). Extend each to maximal F_x in U. Distinct x,y give distinct maximal families because A_xy and A_yx are complementary and both cannot belong to one. Hence there are at most lambda(U) vertices (if there are only two vertices, the same count applies whenever their comparison sets are nonempty and complementary). For three or more vertices the three-vertex condition alone ensures nonempty comparison sets.

Conversely, using ALL lambda(U) maximal families as vertices, fix a list of the complementary pairs of U. For row i in I, assign a family its binary word recording whether i is in its chosen member of each complementary pair. Order the families lexicographically by this row word with 1 larger than 0. Two distinct families differ at a first complementary pair, and at that pair their bits are opposite in EVERY row, so each row order is strict and the comparison set A_xy equals the member of that pair selected by x. For distinct x,y,z, A_xy and A_xz both belong to F_x and intersect; that row puts x after both y,z. All comparison sets meet and miss each constrained block. Thus this realizes the maximal-family bound exactly for the pure comparison-order system.

In the fully constrained case (no unconstrained rows), let s'=|I| and q be number of blocks. On R_m for m<=lambda(U), choose any m of these vertices and set f_i(X)=max_{a in X} pos_{L_i}(a). This is an order witness: if X is not contained in Y, take a in X\Y, and a row placing a after both elements of Y (for singleton Y add any third distinct vertex, since m>=3); then f_i(X)>f_i(Y). If singleton {a} is contained in edge {a,b}, every block has a row placing a after b and hence f_i({a})=f_i({a,b}); assign the block's own color to the entire row. Reflexive comparable pairs are automatically covered in every color. Add r−q constant coordinates of separate colors if r>q. If k_j=u_j+1, the total number of rows is r+sum u_j. Any unused allowance of c may be filled by additional constant rows of an existing color. This is a finite order witness, not a numerical layout construction. The analogous max-rank realization and three-suitable condition are credited to Dong–Wang Lemma 2.3; our exact maximal-family capacity and its lower below work for every block-size profile.

For the fully constrained universe on n0=sum k_j<=2c effective rows, |U|=prod_j(2^k_j−2). Its largest cardinality layer has size at least |U|/(n0+1); complement symmetry allows a largest layer of size l<=n0/2. Since q>=1, l>=1. Choose a coordinate present in at least 1/n0 of this layer. Among its sets containing that coordinate, each is distinct, no two are complementary, and for any choice of one member of each of their complementary pairs the chosen sets are intersecting: two small chosen sets contain the common coordinate; two large complements intersect (for equal half size only complements can be disjoint, and the original sets share a coordinate); a small A and a complement of another small B are disjoint only if A subset B, which forces A=B by their equal size. Thus every binary choice extends to a different maximal intersecting family. We have

    log_2 lambda(U)>= |U|/[n0(n0+1)].                           (6)

The same reasoning on the full powerset of n0>=2, with no blocks and a nonempty middle layer, gives the unrestricted bound. The unrestricted three-suitable equivalence is Dushnik's classical identity d=min{a:lambda(2^[a])>=m}, also Dong–Wang Lemma 2.4. Combining (5),(6) there gives D=d+O(log(d+2)).

## 3. General color-dependent covering witness: strict comparisons

Fix any (r,s) covering, write c=s−r, and for singleton x write z_i(x)=f_i({x}), b_i(x)=gamma_i(z_i(x)). Because reflexive comparability is covered in all r colors, each b(x) uses all r different colors among its s coordinates. In particular s>=r.

For distinct singleton vertices x,y,z, the nonorder relation {x} not<= {y,z} is witnessed by i with

    z_i(x)>f_i({y,z})>=max(z_i(y),z_i(z)).                        (7)

Also for any x!=y and any color j, the comparable pair {x}<={x,y} requires an i of color j at x with z_i(x)=f_i({x,y})>=z_i(y). Thus within the set of rows of color j at x, it cannot happen that z_i(x)<z_i(y) at every row.

First partition the singleton vertices by their entire color words b(x) in [r]^s (at most r^s possibilities). On any part, rows for each color form the same block for every vertex. In a block with one row the values must be identical throughout that part, by the two ordered-pair constraints. Such rows cannot witness (7), so discard them. Within a block of at least two rows, no pair of vertices is strictly ordered the same way in every row. We now refine the weak orders to strict total orders while preserving every original strict comparison and making each block contain both orientations of every pair.

Here is an explicit tie refinement on a finite vertex collection. Replace each row's weak values by their increasing integer ranks (ties equal), and let sigma(x) be their sum over that block. Break ties in every row by *decreasing* sigma. For pairs where some strict comparisons go both ways, nothing needs changing. If all weak comparisons have x<=y and at least one is strict, sigma(x)<sigma(y), and the nonunanimity condition guarantees a tied row; in that row y precedes x, opposite to the strict comparison. The reverse situation is symmetric. If all row values are tied, use any fixed vertex ID order as a final tie-break in one designated row and its reverse in a second designated row (arbitrary in others). Therefore every pair has both orientations in the block. The refinement is valid independently in every block, and preserves (7).

The nontrivial block sizes k_j have sum excess sum(k_j−1)=s−r=c. Applying §2 with |U|=prod(2^k_j−2) gives for m>=3 (small parts of size <=2 can be covered by the same upper bound if c>=1)

    m <= r^s max(2, 2^(2^Phi(r,c)/2)).                           (8)

Indeed for a part of size >=3, strict 3-suitability holds after removing constant singleton blocks; if no blocks remain this is impossible. A part of size at most two costs at most the displayed max. This proves an all-embedding, not just fixed-row, capacity bound. But (8) alone is useless for very large r,s. The next step removes both.

## 4. Arbitrary-slack sunflower localization

For each singleton vertex x define D_x to consist of every row i whose color b_i(x) occurs at least twice among the s rows at x. If a color occurs k>=2 times, its contribution to the row excess c=s−r is k−1. Thus |D_x|<=2c. Moreover if z_i(x)<z_i(y) then i belongs to D_x: under the actual comparability {x}<={x,y}, this row cannot be equal at the endpoints, so its color must be witnessed by a different row at x. In particular c=0 is impossible for m>=3, since all singleton pairs would tie in every coordinate, contradicting (7).

Consider ANY family of distinct singleton vertices forming a sunflower of their D_x sets with common core K, so D_y intersect D_z=K for each distinct y,z. Empty petals and repeated identical D_x sets are permitted provided they are literally a sunflower. For every distinct x,y,z in this family, (7) uses a row in D_y intersect D_z=K. Hence the core rows alone retain THREE-suitability on the sunflower vertices. If K is empty this immediately bounds the family by two vertices.

For a vertex x, partition its repeated-color rows D_x into original repeated color classes (each size k>=2). On core K distinguish the full classes, those entirely contained in K, from the leftover core rows belonging to classes extending outside K. Forget actual color names and identity of the external rows. Pigeonhole the sunflower vertices by the list of full subclasses of K and the collection of leftover rows; there are at most T=(2c+1)^(2c) types (assign each core row an ID in {1,...,2c} for its full block or zero for leftovers, using an arbitrary canonical naming). In any part of this partition, full core groups are identical at all vertices. They inherit the weak-order nonunanimity constraint of §3 in both directions. Refine them via the same tie procedure, while in each leftover row refine arbitrarily preserving original strict comparisons. Now core three-suitability still holds, and all comparison sets lie in the complement-closed universe U with a meet/miss requirement in every full block, no restriction on leftover rows.

The crucial volume bound uses the color-excess ledger of ANY one vertex x in the part. Each original repeated color group of size k either is fully present in K, contributing 2^k−2 possibilities to U, or has at most k−1 core rows, contributing at most 2^(k−1); if absent it contributes one. The total excess of those original groups is exactly c. For all k>=2 we have

    max(2^k−2, 2^(k−1)) <= 6^((k−1)/2).                         (9)

For k=2,3 verify directly; for k>=3 the consecutive ratio (2^(k+1)−2)/(2^k−2) <= 7/3 < sqrt(6), and 2<sqrt(6). Consequently |U|<=6^(c/2), irrespective of r,s or of any chain lengths. By §2 the size of every part with >=3 vertices is at most 2^(|U|/2). With the trivial small-part bound included, every sunflower family has size at most

    T B,    B=2^ceil(6^(c/2)).

Take L=T B+1. If any particular D_x occurs at least L times, these vertices themselves yield a forbidden sunflower. The classical Erdős–Rado sunflower lemma for sets of size at most h=2c says a family of more than h!(L−1)^h distinct sets has an L-member sunflower. The bounded-size form follows by padding each distinct set to size h with private dummy symbols (a sunflower core cannot contain private padding); the uniform-size lemma follows by the standard maximal-disjoint-family induction. For completeness, if there are L pairwise disjoint h-sets they are a sunflower with empty core. Otherwise a maximal disjoint family of at most L−1 covers at most h(L−1) elements and meets every set. Some element belongs to more than (h−1)!(L−1)^(h−1) sets, to which induction after removing that element applies. This proves the claimed bound. Hence after accounting for multiplicities,

    m <= (2c)! (L−1)^(2c+1),
    log_2 log_2 m <= (c/2)log_2 6 + O(log(c+2)).                (10)

The absolute O constant follows from log_2(L−1)=2c log_2(2c+1)+ceil(6^(c/2)). This is the new arbitrary-slack lower. It is not a reduction to Dong–Wang's row-constant matrices; the original arbitrary weak orders and color dependences have been handled by the repeated-color support and sunflower.

## 5. Uniform extremal profile and dimension consequence

The maximum in (1) is over finitely many integer lists. For any fixed q, a(u)=log_2(2^(u+1)−2) has positive diminishing increments in u>=1, so a balanced list with total c attains the maximum for that q; the variational expression can therefore be evaluated by checking q=1,...,min(r,c). No claim that every maximizer must use only parts 1 and 2 for finite c is needed. The increment Phi(r,c+1)−Phi(r,c) is at least one for every r>=1,c>=0: for c=0 add a part 1; otherwise increase one optimal part by one, whose multiplier exceeds two. Inequality (9) gives Phi<=a c with a=(log_2 6)/2, while for r>=c/2 rounded upward, a list of twos and at most one one yields Phi>=a c−O(1).

Write c0=C(m,r). We always have c0<=d: start with an ordinary d-coordinate order witness and add r constant coordinates, one for each color, assigning any existing color to the other d coordinates. This covers all comparable pairs. For r<=d^2, take a minimal covering s=r+c0<=d^2+d and apply (8). Since D=d+O(log(d+2)), log_2 m=2^D dominates s log_2 r and additive constants uniformly for all sufficiently large m. Therefore

    Phi(r,c0) >= D−O(1)    if r<=d^2.                          (11)

If r>d^2 then r>=c0 and (10) together with the unlimited-list lower Phi(r,c0)>=a c0−O(1) gives

    Phi(r,c0) >= D−O(log(d+2)).                               (12)

By the unit-or-more increments, c*(m,r)<=c0+O(log(d+2)). Conversely take c=c*(m,r)+A log_2(d+2) rounded up for a sufficiently large absolute A. We have c*<=ceil(D) since one part c yields Phi>=c. Hence c=O(d) uniformly and Phi(r,c)>=D+A log_2(d+2). Choose its optimizing integer list of nontrivial block sizes and append unused singleton colors. By (6), the number of usable maximal families on these <=2c effective coordinates has log_2 lambda >= 2^Phi/[2c(2c+1)] >= log_2 m for sufficiently large absolute A. The exact construction of §2 gives a covering, so c0<=c. This proves (2). The absolute-error estimates are uniform for every r, with no restriction on how many zero-cost singleton blocks occur.

For (3), (10) gives c0>=D/a−O(log(d+2)) for every r. Choose r large enough to permit an unlimited near-optimal list of twos, and c=ceil(D/a)+O(log(d+2)) so (6) gives at least m families. This yields the matching upper, proving the optimal increment to lower order. In fact for all r sufficiently large to permit that list the same asymptotic holds. When r=d (the product-compiler use in Dong–Wang Theorem 3.3), the optimal dimension increment is therefore also beta d+O(log d), beta=2/log_2 6. Their already-proved R_m x R_m upper remains valid and is asymptotically best achievable by ANY single covering application of their method, although the actual product could admit better unrelated constructions.

Finally the precise Dong–Wang Theorem 5.6 states existence of an (r,s) covering iff dim(R_m x [N]^r)<=s for every finite chain [N], and even iff it holds for one computably sufficiently large N depending on R_m,r,s. For s=r+c0 the upper holds for all N. For s=r+c0−1 no covering exists, so for some finite N0 that upper fails and then fails for all larger N by induced-subposet monotonicity. Thus for every sufficiently large N the dimension is exactly r+c0. Substituting (2) proves (4). This final argument uses their existing equivalence, not a new grid-order construction.

## 6. Exact reproduction and scope

The standard-library Python fixture enumerates finite complement-closed universes, maximal intersecting families, the actual strict family orders and singleton/edge comparable cover witnesses; tests arbitrary weak row ties and the strict refinement; verifies repeated-color deficit checks and actual sunflower-core witnesses on finite physical coverings, partition products, and the exact integer optimization behind (1),(9). The finite tests are not a proof of the asymptotic sunflower argument or the cited dimension theorem. All arithmetic is exact. No held numerical, model or grid-layout implementation is used.
