# Three colors suffice in the majority coloring game on all fixed-density random graphs

## Result and scope

**Theorem.** Let G be the Erdős–Rényi graph G(n,p), where 0<p<1 is arbitrary and fixed. With probability tending to one as n tends to infinity, Alice has a winning strategy in the majority coloring game using three colors, against every Bob strategy. The same conclusion holds for variable p=p(n) satisfying p³ log n → ∞. In fact, Alice can maintain the stronger property that every currently uncolored vertex has at least one legal color until the game ends.

This proves the upper-bound half of a specific current conjecture, not its lower-bound half. In [Cambie, Heckel, Sankarnarayanan and Zwaneveld, arXiv:2611.32746v1, Nov. 24, 2026](https://arxiv.org/html/2611.32746v1), Proposition 2.1 gives floor(2/p)+1 colors with high probability. Theorem 2.2 and that proposition give equality to three for fixed p>2/3. Immediately before Theorem 2.2 the authors conjecture equality to three for every fixed 0<p<1; their AI declaration explicitly does not claim the suggested all-density extension. The proof here replaces the density-dependent upper bound by the absolute constant three and extends it to some p tending to zero. We make **no claim** that the two-color lower bound is established for p≤2/3. In particular, we do not claim the entire equality conjecture.

Related potential methods for discrepancy claiming games include [Alon, Krivelevich, Spencer and Szabó, EJC 2005](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v12i1r51) and the recent [Mao, Wei and Yang, arXiv:2606.13309v2](https://arxiv.org/abs/2606.13309). Those are not the majority coloring game in which each player legally assigns one of three colors. The new ingredient here is a pointwise weighted median inequality for three-color incidence tests, followed by a bounded-exception legality bootstrap rather than assuming the prescribed color is legal. The structural majority-game work [arXiv:2609.37796](https://arxiv.org/abs/2609.37796) concerns other graph classes and complexity. Direct arXiv, web and GitHub-title searches through Dec. 31, 2026 found no equal-scope proof. This is a pure combinatorial existence theorem; it makes no claim about implementation, running time, sampling, or hardware.

## 1. Game and simultaneous incidence tests

The graph is finite and simple. Alice plays first. Each move colors one uncolored vertex irrevocably; legality requires that for every colored vertex v the number of already-colored neighbors whose color equals its color is at most b(v)=floor(deg(v)/2). Alice wants every vertex eventually colored. Bob may choose any legal move.

A test j has, for each vertex x and each color c in {1,2,3}, a number f_j(x,c) in {0,1}. Use exactly the following tests:

* For each vertex v and color c, the single test (v,c) has f_j(x,c)=1 if x is adjacent to v, and all its other entries are zero.
* For every ordered triple (v1,v2,v3) of distinct vertices, the triple test has f_j(x,c)=1 if x is adjacent to v_c.

Let s_j(x)=sum_c f_j(x,c), and define the reserve function

    beta(0)=0, beta(1)=1/2, beta(2)=3/4, beta(3)=1.

If U is the current set of uncolored vertices, define the score

    S_j = sum_{x not in U} f_j(x,color(x)) + sum_{x in U} beta(s_j(x)).

Each term is nonnegative, and an individual move changes each score by at most one in absolute value. For singles,

    S_(v,c) = colored_c_neighbors(v) + deg_U(v)/2.          (1)

For triples, the colored part is the sum of the three respective neighbor-color counts, not a count of vertices; thus it is no smaller than the sum of any three nonnegative specified lower bounds on those counts.

### Pointwise weighted median inequality

For arbitrary nonnegative test weights w_j and a fixed vertex x, set

    A_c(x)=sum_j w_j f_j(x,c),
    W_s(x)=sum_{j: s_j(x)=s} w_j.

Write Amin ≤ Amid ≤ Amax for their sorted values. For any pair of distinct colors, the sum of their A-values is at least W2+2W3, because each test of size two meets the pair and each size-three test contains both. The pair of smallest values therefore satisfies

    Amid ≥ (Amin+Amid)/2 ≥ W2/2 + W3.

Using sum_c A_c=W1+2W2+3W3 gives

    Amax+Amin = sum_c A_c-Amid
              ≤ W1+3W2/2+2W3 = 2 sum_j w_j beta(s_j(x)).

For G(x,c)=sum_j w_j(f_j(x,c)-beta(s_j(x))) this proves

    max_c G(x,c)+min_c G(x,c) ≤ 0.                         (2)

There is no independence assumption on the test family or weights.

## 2. A potential that survives arbitrary Bob replies and charged illegality

Choose a real parameter 0<p<1 and let

    delta = p²/64, eta = delta/4, tau = p eta/16,
    K = ceil(64/(p eta)), epsilon = p eta/(100 * 3^K),
    lambda = epsilon/16.

Assume n is sufficiently large, and assume two deterministic graph properties:

(A) Every pair of distinct vertices has at least p² n/2 common neighbors.

(B) For every U of size at least eta n, at most K vertices v have deg_U(v) ≤ p eta n/4.

For each triple j put B_j=b(v1)+b(v2)+b(v3) and choose its threshold T_j=B_j-2 delta n. For each single j=(v,c), put T_j=deg(v)/2+epsilon n.

At the empty coloring S_j=deg(v)/2 for a single. For a triple, the difference between half the sum of degrees and the initial score is

    (sum_i deg(v_i))/2 - S_j
       = #{x:s_j(x)=2}/4 + #{x:s_j(x)=3}/2
       ≥ |N(v1) intersect N(v2)|/4 ≥ p² n/8.

Rounding half-degrees down loses at most 3/2. For sufficiently large n, this yields S_j ≤ B_j-4 delta n. Thus every threshold is initially ahead of the score by at least epsilon n (epsilon≤2 delta).

Define

    Phi = sum_j exp(lambda (S_j-T_j)),

and note Phi_initial ≤ 4n³ exp(-lambda epsilon n).

A controlled round starts with Alice and, unless the game has already ended, continues with Bob. Freeze the positive weights w_j=exp(lambda (S_j-T_j)) at the start of the round. Alice intends to choose an uncolored vertex x maximizing max_c G(x,c), and give it a color minimizing G(x,c). For any other uncolored vertex y and any color c' of Bob, even without requiring his hypothetical move to be legal,

    G(x,intended)+G(y,c') ≤ min_c G(x,c)+max_c G(x,c) ≤ 0.

For these two moves the hypothetical total score increment Z_j has |Z_j|≤2 and sum_j w_j Z_j≤0. For 0<lambda≤1/4,

    exp(lambda Z_j) ≤ 1 + lambda Z_j + 4 lambda²,

by Taylor's theorem, since the quadratic remainder is bounded above by exp(1/2) (lambda Z_j)²/2 < 4 lambda². Hence the hypothetical round multiplies Phi by at most exp(4lambda²).

The intended color might be illegal. **If that happens, and if x has a legal color, Alice uses any legal color at the same vertex.** Call this one exception and increment a counter D. For every test, the score difference between the repaired and intended colors of x is at most one. Regardless of Bob's actual legal reply y,c', his score increment is exactly the same in the hypothetical computation just made, because f_j depends only on his vertex and color, and his vertex is different from x. In particular one need not assume the hypothetical position is legal. Therefore a repaired round has multiplicative factor at most exp(4lambda²+lambda). A half-round (just Alice's physical move), including a final turn, increases every score by at most one.

As long as the strategy has been followed and the game remains legal, up to n/2 completed rounds and one possible half-round give, at every state of the controlled phase,

    (log Phi)/lambda
       ≤ log(4n³)/lambda - epsilon n + 2lambda n + D + 1
       ≤ D,                                               (3)

provided log(4n³)/lambda ≤ epsilon n/4 and 1 ≤ epsilon n/4. The last inequality uses 2lambda=epsilon/8. Since each positive term of Phi is no greater than Phi, (3) implies simultaneously

    S_(v,c) ≤ deg(v)/2+epsilon n+D,
    S_j ≤ B_j-2 delta n+D for every triple j.              (4)

No claim about choosing a legal repair in every state is being assumed here. The next section proves it and closes the induction.

## 3. Legality and the finite-blocker bootstrap

Call a colored vertex y saturated if the count of its same-color colored neighbors is b(y). If giving color c to an uncolored x is illegal in an otherwise legal position, at least one of two events occurs:

* x already has more than b(x) neighbors colored c; or
* a colored neighbor y of x of color c is saturated.

In the first event there can be at most one such color c, since two counts exceeding floor(deg(x)/2) would sum to more than deg(x). In the second event, witnesses for different colors are necessarily different colored vertices. Also a self-witness x cannot coincide with a colored witness. Consequently if all three colors were illegal at x there would be three distinct vertices whose relevant counts in colors 1,2,3 respectively are at least b(v1), b(v2), b(v3). Their triple score would be at least B_j.

It follows from (4) that if D<2 delta n then every uncolored x has a legal color, including Alice's selected vertex. This includes Bob's intervening positions. We now show D never reaches tau n while a controlled round starts with |U|≥eta n.

At an exception attribute that exception to any one witness y for illegality of the intended color. In either kind of witness, its relevant colored-neighbor count is at least b(y)≥deg(y)/2-1/2. By the single-score bound (4), immediately before that exception,

    deg_U(y) ≤ 2 epsilon n + 2 D + 1.                     (5)

Suppose towards contradiction that some exception during the controlled phase first raises D to at least tau n. Consider its pre-move position. All earlier exceptions also started with |U|≥eta n and D<tau n. At each of them, including the current one, (5) gave

    deg_U(y) ≤ 2 epsilon n + 2 tau n + 1 ≤ p eta n/4

for sufficiently large n, since 2tau=p eta/8 and epsilon≤p eta/300. The sets U only shrink. Thus every distinct blocker seen up to the purported first crossing is still a low-degree vertex in its pre-move U, for which |U|≥eta n. Property (B) bounds the number of those distinct blockers by K.

Order them y1,...,y_l by first attribution. At its first attribution, yi has at most 2 epsilon n+2D_i+1 uncolored neighbors by (5), where D_i is the number of preceding exceptions. An exceptional move attributed to yi must color one of those uncolored neighbors or yi itself: after an uncolored vertex is colored it cannot be selected again. Thus, counting exceptions through and including the putative crossing, the number C_i of exceptions attributed to yi satisfies

    C_i ≤ 2 epsilon n + 2 D_i + 2
        ≤ 2 epsilon n + 2 sum_{j<i} C_j + 2.

The second inequality holds because at the first attribution no later blocker has yet appeared. Induction over i gives

    sum_{i≤l} C_i ≤ (epsilon n+1)(3^l-1)
                  ≤ (epsilon n+1)(3^K-1) < tau n.        (6)

For the strict final inequality, epsilon * 3^K=p eta/100, tau=p eta/16, and n large enough that 3^K ≤ p eta n/100. This contradicts the purported crossing, including the exceptional move that would cross the threshold.

Alice can therefore always implement the stated strategy, and D<tau n throughout. Indeed, until a first crossing could occur, the legality condition D<2 delta n ensures a repair can be chosen, and all the potential estimates apply inductively. There is no circular assumption of legality.

Stop the controlled phase at the first start of an Alice turn with |U|<eta n, unless the graph was fully colored sooner. The last Bob reply in the preceding controlled round obeys the same bounds; it introduces no exception. At the start of the unrestricted tail (4) gives S_j ≤ B_j-2 delta n+tau n for every triple. Fewer than eta n individual moves remain, each changing every score by at most one. Every triple score thus stays strictly less than B_j, since tau+eta<2 delta. At every tail position, the same three-witness argument gives at least one legal color at every uncolored vertex, regardless of earlier choices. Alice may now play any legal move. Finite termination colors the entire graph and proves the deterministic assertion under (A), (B) and the stated numerical large-n conditions.

## 4. Random graphs satisfy the hypotheses

For every fixed pair of distinct vertices, the number of their common neighbors in G(n,p) is Bin(n-2,p²). For n large, a Chernoff bound and union bound over the at most n² pairs show (A) with failure probability at most n² exp(-c p² n) for an absolute c>0.

For (B), suppose |U|≥eta n and choose Y of K+1 vertices with deg_U(y)≤p eta n/4 for all y in Y. Then the edges between the disjoint sets Y and U minus Y are at most (K+1)p eta n/4. Provided n≥2(K+1)/eta, their independent binomial count has mean at least (K+1)p eta n/2. Its lower-tail probability is at most exp(-(K+1)p eta n/16) ≤ exp(-4n), by the standard Chernoff bound for a one-half downward deviation. Union over U and Y gives total failure probability at most 2^n n^(K+1) exp(-4n).

For fixed p, K, eta, epsilon and lambda are constants with epsilon,eta>0. All preceding large-n conditions hold and both failure probabilities vanish.

More generally if p³ log n → ∞, then K=O(p^(-3))=o(log n). Also p eta=Theta(p³), 3^K=n^o(1), and epsilon=n^(-o(1)); consequently lambda epsilon n dominates log n, epsilon n grows without bound, 3^K=o(p eta n), and 1=o(p eta n). Further n≥2(K+1)/eta eventually, p² n dominates log n, and (K+1)log n=o(n). This verifies *all* large-n inequalities invoked in Sections 2–3, and both probability bounds tend to zero. The same deterministic strategy therefore works with high probability in this variable-density regime.

## 5. Reproduction

The accompanying standard-library Python verification checks exact finite instances of the weighted median inequality, actual paired test increments including repaired color debits, triple reserves and floor rounding, distinct-witness logic, the exception recurrence and all parameter inequalities. Those controls are finite arithmetic checks accompanying the universal symbolic argument above, not a simulation of random graphs, a game-solving implementation, or a substitute for the proof.
