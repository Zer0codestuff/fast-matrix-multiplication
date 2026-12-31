# Ordinary chromatic number with sublinear clique number: a sharp asymptotic half-degree bound

> **Prior-art and sequel note (31 Dec 2026):** Wu and Peng (Zenodo 25115320, 12 Dec 2026, unrefereed) also state $\chi(G)\le(1/2+o(1))\Delta$ for $\omega=o(\Delta)$ and asymptotic Reed with error $O(\sqrt\Delta\log\Delta)$. For our full general-$\omega$ proof removing the logarithm in the linear clique regime, see [results/reed-asymptotic-log-free](../reed-asymptotic-log-free/README.md).

Candidate theorem, 30 December 2026. Finite, simple, undirected graphs; ordinary vertex coloring only.

## Main result

Write D for maximum degree and w for clique number. For D >= 1 put

    U = w^2 + D,
    t = max{4 ceil((D U)^(1/3)), 16 ceil(log_2(D+2)), 8}.

Then

    chi(G) <= min{D+1, ceil(D/2)+2t}.                      (1)

In particular chi(G) <= D/2 + O((D w^2 + D^2)^(1/3) + log(D+2)).
For every family with D -> infinity and w=o(D), this gives

    chi(G) <= (1/2+o(1))D,                               (2)

with no assumption on |V(G)| relative to D. The universal coefficient 1/2 in (2) is optimal: there are graphs with w=o(D) and chi(G) >= (1/2-o(1))D. The theorem is an asymptotic small-clique regime of Reed's conjecture, not the full conjectured integer bound. No polynomial-time algorithm for realizing (1), list coloring extension, or hardware performance is asserted.

## 1. Two levels of color exchanges

The greedy bound handles the case ceil(D/2)+2t >= D+1. Assume otherwise. Set k=ceil(D/2)+t and delta=2k-D >= 2t. Then k <= D. Let C be the finite nonempty family of proper partial k-colorings having the maximum possible number of colored vertices. A blank vertex in any such coloring must see every one of the k colors. A *unique donor* of a blank h is a neighbor y whose color is supplied to h by y alone. Write P_x for the vertices to which a colored vertex x is a unique donor, whether or not those vertices are currently blank. A transfer colors one blank recipient h with its unique donor y's color and uncolors y, preserving membership in C. The inverse transfer is legal: prior to transfer y had no neighbor of its own color, and afterwards h is its only neighbor of that color.

We may restrict C to colorings leaving a specified set W blank, provided that restriction is nonempty. Call a blank vertex free if it is not in W. For colored x put c_x=|P_x intersect free|; put c_x=0 for blank x. For a vertex z put H_z=|N(z) intersect free|. Only transfers to free recipients will be counted, so all of them preserve blankness of W. No assumption of existence of a maximum coloring with an arbitrary W is needed; every conditional assertion is made only for a nonempty family.

Every blank h has at least delta unique donors: if q of the k colors occur exactly once around h, then at least q+2(k-q) colored neighbors are needed, so q >= 2k-D. Removing the possibility of a specified color loses at most one donor.

The next point is the new reverse bound. Fix a colored x of color alpha and one coloring in C. For colored y in P_x with color different from alpha, consider the set R_y=P_y intersect free. Partition the positive-count y into S (|R_y| >= 2) and B (|R_y|=1).

**Lemma 1 (classwise recipient clique).** The sum of the sizes of all these recipient sets satisfies

    sum_{y in S union B} |R_y| <= w^2 + D = U.            (3)

**Proof.** Each R_y is a clique. Otherwise uncolor y and give its color to two nonadjacent members of R_y, increasing the number of colored vertices.

Take two different-colored y,z in S. Their recipient sets have at least two members each, so choose distinct recipients h in R_y and h' in R_z. The two transfers can be made simultaneously: the colors are different and uniqueness excludes any other neighbor of the desired color. The transferred vertices y,z are now blank, and each still has x as its only alpha-colored neighbor. If they were nonadjacent, we could uncolor x and color both alpha, gaining one colored vertex relative to the original coloring. Therefore representatives of the different colors in S are pairwise adjacent, and there are at most w such colors.

Fix one such color beta, and consider its donors in S. Their R_y are disjoint, since a recipient has just one neighbor of color beta. If y,z are different donors of beta and h in R_y, h' in R_z are nonadjacent, uncolor both donors and color both h,h' beta. This is proper, again by uniqueness. The two donors y,z are nonadjacent (they formerly shared beta), so uncolor x and color both donors alpha, gaining one colored vertex. Thus every pair of recipients from different donors of beta is adjacent. Along with the within-donor clique property, their entire union is a clique. Its size, which is the sum of the c_y for this color, is at most w. Sum over the at most w colors in S. The donors in B contribute one apiece and there are at most D of them since they are in N(x). This proves (3). All improving recolorings avoid W. They need not preserve any additional conditioning or the color class of x, because the contradiction is to global maximality. □

Notice that we count *different donors in one color class* by the physical union of their free recipients, not by the size of the donor class. This is why (3) has no assumption on the number of vertices, on neighborhood independence, or on uniform sizes of color classes.

## 2. A conditional two-level counting bound

Put a=2^(-t). We prove, simultaneously for all W and all sets I of vertices, whenever the indicated family is nonempty,

    Pr[H_z >= t-1 | H_b < t for every b in I] <= a,        (4)

under the uniform law on C with W blank. The induction parameter is |I|. Denote by A the family after conditioning, and by Pr_A and E_A its uniform law and expectation. All quantities depend on W through the definition of free.

### 2.1 Reverse transfers to the recipients of one fixed color

For I empty set B_x=0. Otherwise let B_x be the indicator that some b in I of distance at most three from x has H_b >= t-1. By induction for sets of size |I|-1,

    Pr_A[H_b >= t-1] <= a/(1-a) <= 2a                  (5)

for every b. Indeed, omit any one condition, bound the event under the shorter conditioning and divide by the probability of restoring the condition, which is at least 1-a. The shorter conditioned family is nonempty because A is. Consequently

    E_A B_x <= 8 D^3 a,                                (6)

using |ball_3(x)| <= 1+D+D^2+D^3 <= 4D^3. These bounds require no graph-order-dependent concentration. For I empty the error is zero.

Fix a vertex x and further split the subfamily with x colored by its exact color alpha and its entire alpha-color class. In any one resulting nonempty subfamily A', for each free h in P_x count transfers to h from a color other than alpha. Before excluding transfers that violate a condition, each such h offers at least delta-1 choices. The fixed class stays unchanged, and the set of members of W stays blank. If a transfer violates a condition H_b<t, the newly blank donor y is a neighbor of b and has distance at most two from x. Since the violation can only increase H_b by one, H_b was t-1 in the original coloring. Thus B_x=1 there. There are at most D k outgoing choices in any coloring, so the count of disallowed transfers is at most D k times the sum of B_x over A'.

Count the allowed transfers backwards. In the resulting coloring the original recipient h is a colored member of P_x, its color is not alpha, and the original donor y is a free recipient of h. The transfer is reversible, with exactly the same fixed alpha-class. Thus the number of reverse transfers from any resulting coloring is bounded by the sum in (3). Including reverse transfers which would violate a condition only increases this upper bound. Summing and dividing gives

    (delta-1) sum_{A'} c_x
       <= U |A'| + D k sum_{A'} B_x.

Sum over the disjoint fixed-class subfamilies. The colorings with x blank contribute zero to c_x. With k<=D and (6),

    (delta-1) E_A c_x <= U + 8D^5 a <= 2U.             (7)

For the last inequality, t >= 16 ceil(log_2(D+2)) implies a <= (D+2)^(-16) and 8D^4 a <= 1. Since U>=D this bounds the error by U. Since delta-1>=t, we obtain the uniform bound

    E_A c_x <= 2U/t.                                    (8)

It is uniform also in the forced blank set W. For I empty the proof used no inductive assertion and gives (8) directly.

### 2.2 Reverse transfers into a neighborhood

First take z at distance greater than three from every b in I (including I empty). For every free h in N(z), count every transfer into h from a unique donor y. All such transfers preserve the conditions on I: only free status at h and y can change, and every affected H_b belongs to a vertex within distance three from z. Thus there are at least delta H_z forward transfers per coloring in A.

In the resulting coloring h is a colored vertex in the *same neighborhood N(z)*; the inverse move uses any free recipient of h. Hence the number of possible reverse transfers is at most sum_{h in N(z)} c_h. This counting is indexed by the original recipient h, not by the possibly much larger two-hop set of donors. Using (8),

    delta E_A H_z <= sum_{h in N(z)} E_A c_h <= 2DU/t,
    E_A H_z <= DU/t^2 <= t/64 =: M.                     (9)

The cube-root choice ensures t^3 >= 64DU.

### 2.3 Factorial moments and restoration of near conditions

For the same far z, condition successively on chosen distinct free neighbors of z, placing the already chosen vertices into W. This does not change any condition H_b<t for b in I: they have distance greater than three from z. The induced conditional family is exactly the original uniform family further restricted to those vertices being blank, counted with their new forced status. The remaining free neighbors of z satisfy (9) in that family. Empty conditional families contribute zero. Therefore induction on r by counting ordered distinct tuples gives

    E_A [(H_z)_r] <= M^r.

Here (h)_r is the descending factorial. Summing the nonnegative binomial expansion,

    E_A[4^H_z] = sum_{r>=0} 3^r E_A[(H_z)_r]/r!
                   <= exp(3M).

Markov's inequality and e^(3/64) <= 64/61 give

    Pr_A[H_z >= t-1] <= 4^(-(t-1)) exp(3t/64)
                        <= 4 (16/61)^t
                        <= a/16.                       (10)

The last step follows from 64*32^8 <= 61^8 and t>=8; the ratio 32/61 is below one. This uses only rational constants in the final estimate.

For general z, omit from I all members at distance at most three from z, obtaining I_far. Its conditioned family is nonempty because A is. Bound the bad event under I_far by (10), just established for any far conditioning of size at most |I|. If no conditions were omitted, we are done. Otherwise restore the omitted conditions one by one. At each step preceding the final restoration the number of conditions is smaller than |I|, so (4) by induction bounds the failure probability of the condition being restored by a. The conditional probability of restoring every omitted condition is at least

    (1-a)^(4D^3) >= 1-4D^3 a >= 1/2.

Here the exponent is an upper bound on the number omitted, and the final inequality follows from t >= 16 ceil(log_2(D+2)). Hence the desired probability under A is at most a/8 <= a. This proves (4), including the base case (which uses I empty throughout and no restoration).

## 3. Completion and sharpness

Take W empty. Beginning with the nonempty family C, add the conditions H_z<t one vertex at a time. At each step (4) implies that the new condition has conditional probability at least 1-a>0. Thus there exists a maximum partial k-coloring in which every vertex has H_z<t. The subgraph induced by the blank vertices has maximum degree at most t-1. Greedily color it using t entirely new colors. This proves chi(G)<=k+t=ceil(D/2)+2t in the nontrivial case and finishes (1). The argument is an existence proof, not a claim that the uniform maximum-partial-coloring law can be sampled efficiently.

For the sharp coefficient in (2), one elementary construction suffices. Let H_0 be the random graph on N vertices with independent edge probability p=N^(-3/4). Its expected number of triangles is O(N^(3/4)), hence with probability tending to one the number of triangles is o(N) (use a threshold N^(7/8)). Put m=ceil(10 N^(3/4) log N). The union bound on independent m-sets is at most

    binom(N,m)(1-p)^(m choose 2)
        <= N^m exp(-p m(m-1)/2) = o(1).

Also with probability tending to one the maximum degree is at most sqrt(N): for each vertex the probability of degree at least d=ceil(sqrt(N)) is at most binom(N-1,d)p^d <= (e Np/d)^d, and summing over vertices gives o(1). Choose a realization with all three properties. Delete one vertex per remaining triangle until H is triangle-free, with n=N-o(N), independence number at most m=o(n), and maximum degree o(n). In G=complement(H), we have w(G)=alpha(H)=o(n), alpha(G)<=2, and D(G)=n-o(n). Thus chi(G)>=ceil(n/2)>=(1/2-o(1))D(G), as claimed. This construction is included only to establish sharpness of the uniform leading coefficient. Stronger classical Ramsey constructions are known.

## 4. Prior-art and scope

Reed (1998) conjectures chi<=ceil((D+1+w)/2). This manuscript does not remove an additive o(D) term in the small-clique regime or prove the general conjecture. The broad finite-order bound in Murff–Arsiwalla, arXiv:2612.39835v1 (23 Dec 2026), Theorem 1.2 and Corollary 1.3, is local and gives chi<=ceil(3(D+1)/4+w/4). Formula (2) improves its limiting coefficient for arbitrary sublinear clique numbers and arbitrary graph orders; their bound remains complementary for large w. The earlier global asymptotic coefficient 0.119 is in Hurley–de Joannis de Verclos–Kang, arXiv:2007.07874; see the above current comparator for its conditional/unconditional distinction. Bonamy et al., arXiv:1803.01051 / JCTB 2022, give chi<=72 D sqrt(log w/log D) in their regime; their result can be stronger for very small w. The October 2026 OpenAI work on the Alon–Krivelevich–Sudakov conjecture gives stronger O_r(D/log D) bounds for each fixed forbidden clique size r (also correspondence coloring). These are not new consequences claimed here.

Peng–Wu, “Reed's bound above two thirds of the order”, Zenodo 10.5281/zenodo.24991036 (9 Dec 2026), reports the coefficient 1/2+o(1) with sublinear clique number at fixed positive degree density D>=c|V|. The indexed author abstract explicitly attributes that regime to the Knierim–Su clique-factor theorem. The linked full PDF was unavailable in the present primary-source check; the reported dense regime is credited, and no sharper claim about its proof or errors is made. The present bound is uniform without that density assumption and has an explicit error depending only on D,w.

The transfer-counting and conditioned-neighborhood framework is inspired by the current strong-edge theorem of Cheng–Wang, arXiv:2612.29989v1 (18 Dec 2026), especially Sections 2.3–2.5. Their setting is the square of a line graph, has a different critical palette, and uses substantial recursive exchange and weighted flag-algebra stability machinery to prove the sharp Erdős–Nešetřil constant. The same-color recipient-union argument in Lemma 1 is for ordinary vertex coloring, and the two-level reverse count above replaces the recursive large-clique analysis for the sublinear-clique regime. We are not claiming their result as ours or applying their final special-graph theorem to arbitrary graphs. The local conditioning/factorial-moment approach and the basic one-donor transfer are credited to that paper.

Direct primary links:
- https://arxiv.org/html/2612.39835v1
- https://arxiv.org/html/2612.29989v1
- https://arxiv.org/abs/1803.01051
- https://arxiv.org/abs/2007.07874
- https://github.com/openai/math/blob/main/preprints/Correspondence-Coloring-Graphs-with-a-Forbidden-Clique-October-5-2026/build/main.tex (October 5, 2026, correspondence coloring with a forbidden clique)
- https://zenodo.org/records/24991036 (primary PDF inaccessible during this check; indexed author abstract at https://aixiv.online/abs/2612.03019)

Current public research and 2025–26 preprint searches checked the exact small-clique, all-orders, ordinary scope before and after the proof. No equal unrestricted result was located. This is not a priority guarantee or peer-reviewed publication.
