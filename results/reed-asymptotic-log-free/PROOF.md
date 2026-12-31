# Reed's conjecture up to an O(sqrt(Delta)) error in the linear clique regime

31 December 2026. Finite simple graphs, ordinary vertex coloring. Status: complete written proof plus the finite checks in `verify.py`. It has not been refereed and has not been formalized in Lean.

## 0. Results and what is new

**Theorem 1.** Let G have maximum degree at most D and clique number at most w, where D >= 2 and w >= 1. Then

    chi(G) <= ceil((D+w)/2) + 21 min{ D/sqrt(w), D^(2/3) }.

There is no condition on |V(G)| and no logarithm. For w >= cD the error is at most 21 sqrt(D/c). For every w it is at most 21 D^(2/3) = o(D), so the asymptotic form of Reed's conjecture, chi <= (D+w)/2 + o(D), holds uniformly in w and in the order of G.

**Corollary 2 (error in terms of the gap).** Let 0 < c <= 2/3, let g = Delta(G)+1-omega(G) >= 1 and suppose omega(G) >= c(Delta(G)+1). Then

    chi(G) <= ceil((Delta+1+omega)/2) + 37 sqrt(g/c).

**Corollary 3 (every weight below 1/2).** For each fixed eps < 1/2 there is D_eps such that Delta(G) >= D_eps implies chi(G) <= ceil((1-eps)(Delta+1) + eps*omega).

Blow-ups of C5 show that no weight above 1/2 is possible (Section 7). The exact rounded conjecture is **not** proved here.

### Prior art, stated plainly

The task brief named 1/26 as the record. That is out of date.

| Source | Bound | Status |
|---|---|---|
| Bonamy, Perrett, Postle (arXiv:1810.06704) | eps = 1/26, large Delta | published |
| Hurley, de Joannis de Verclos, Kang (arXiv:2007.07874) | eps = 0.119, large Delta | published |
| Murff, Arsiwalla (arXiv:2612.39835, 23 Dec 2026) | eps = 1/4, all Delta | preprint; authors report a Lean check |
| Cheng, Ding, Jiang (GitHub, 14 Dec 2026) | (Delta+omega)/2 + O(n^(2/3)), n = order | draft; authors report a Lean check |
| Wu, Peng (Zenodo 25115320, v2.0.0, 12 Dec 2026) | ceil((D'+w)/2) + 2^17 ceil(log2 D') ceil(sqrt(D')), D' = Delta+1; O(sqrt(g) log 2g) in the gap; a local version; every eps < 1/2 | preprint, not refereed; its proof was read in part and not verified here |

Consequences:

1. The asymptotic Reed conjecture and Corollary 3 are **not new statements**. Wu and Peng claim both. This file gives an independent and different proof.
2. The case w = o(D) of that preprint also states the headline of our earlier small-clique note (chi <= (1/2+o(1))D for every order). The priority wording in that note needs correcting.
3. What appears to be new is the size of the error. For w >= cD, Theorem 1 gives O_c(sqrt(D)) instead of O(sqrt(D) log D), and Corollary 2 gives O_c(sqrt(g)) instead of O(sqrt(g) log 2g). Theorem 1 has the smaller explicit error whenever w > D/(6241 ceil(log2 D))^2, and for every w when D <= 10^34.
4. For small w and very large D the Wu-Peng error is smaller than ours. Their local and list versions are not matched here.

I found no log-free bound in searches of arXiv, Zenodo, GitHub and the web on 31 December 2026. That is not a guarantee of priority.

Ingredients taken from others: transfers in a uniformly random maximum partial coloring, conditioning on H_b < t, and the correction weights g are adapted from Cheng and Wang (arXiv:2612.29989, Section 2). Simultaneous shifts along two paths with a common color sequence occur in Cheng-Ding-Jiang (Lemma 5) and Wu-Peng (Lemma 7). The points specific to this proof are the use of chain ends as the recursive object, the joint clique bound |Gamma|+N <= w of Lemma 2, and the quadratic recursion (5) it produces.

## 1. Setup and reductions

If w = 1 then G has no edges and chi <= 1. If w > D then ceil((D+w)/2) >= D+1 >= chi. So let 2 <= w <= D. Put

    y = max{w, D^(2/3)},   Z = D/sqrt(y) = min{D/sqrt(w), D^(2/3)},
    s = ceil(Z),   k = ceil((D+w)/2) + s,   t = ceil(3 + 19.5 Z).

If 21Z >= D/2, the claimed bound is at least (D+w)/2 + D/2 >= D+1 >= chi. If k > D then chi <= D+1 <= k. So assume

    21Z < D/2  and  k <= D.                                              (1)

Then sqrt(y) > 42, hence D >= y > 1764, and Z >= sqrt(D) > 42. Write delta = 2k-D, so delta >= w+2s.

Let C be the set of proper partial k-colorings of G that color the maximum possible number of vertices. For phi in C the uncolored vertices are called blank. Given a set W of vertices, use only those phi in C for which W is blank. F = F(phi) denotes the set of blank vertices outside W, called **free**. Put H_z = |N(z) cap F|. For a set I of vertices let

    C(W,I) = { phi in C : W is blank and H_b < t for all b in I }.

**Donors.** A blank vertex h sees all k colors, since otherwise it could be colored. A *donor* of h is a neighbor y that is the only neighbor of h with the color of y. If q colors occur exactly once around h and h has r blank neighbors, then q + 2(k-q) <= D - r. So h has at least

    delta + r                                                            (2)

donors, all of different colors.

**Transfer.** For a free h and a donor y of h, give h the color of y and uncolor y. The result is proper, has the same number of colored vertices, keeps W blank, and replaces F by (F minus h) plus y. In the new coloring h is the only neighbor of y with that color, so the reverse operation is again a transfer.

## 2. Chain ends

Let alpha_1,...,alpha_j be distinct colors, let A_1,...,A_j be sets of vertices, and let x be in A_1. Define

    K_1 = { v : N(v) cap A_1 = {x} },
    K_i = { v : N(v) cap A_i = {u} for some u in K_(i-1) }   (2 <= i <= j).

For v in K_i the vertex u is the *cell label* of v. Vertices of K_i with the same label form a *cell*. These objects depend only on x and the sets A_i. Below, A_i is always the entire color class of alpha_i in every coloring considered. Let J denote {alpha_1,...,alpha_j}.

**Lemma 1.** If phi in C has color classes A_1,...,A_j, then the blank vertices in K_j form a clique.

*Proof.* Let h, h' in K_j be blank, distinct and nonadjacent. Put v_(j+1) = h, let v_j be its label in A_j, let v_(j-1) be the label of v_j, and so on down to v_1 = x. Define v'_i from h' in the same way. Let i be the largest index with v_i = v'_i. It exists because v_1 = v'_1, and i <= j. Uncolor v_i and, for i <= m <= j, recolor v_(m+1) and v'_(m+1) with alpha_m. For m > i the new class of alpha_m is A_m minus {v_m, v'_m} plus {v_(m+1), v'_(m+1)}, and for m = i it is A_i minus {v_i} plus {v_(i+1), v'_(i+1)}. The only neighbor of v_(m+1) in A_m is v_m, which has been removed, and the same holds with primes. The vertices v_(m+1) and v'_(m+1) are distinct and nonadjacent: for m < j both lie in A_(m+1), and for m = j they are h and h'. So the coloring is proper. Exactly one more vertex is colored than before, contradicting maximality. []

For phi with these classes put N = |K_j cap F|. For a colored vertex h of K_j whose color is not in J let c_h be the number of free vertices for which h is a donor. For a color gamma not in J let K_(j+1)(gamma) be the next set in the chain, formed with A_(j+1) = phi^(-1)(gamma). Its free vertices are exactly the free vertices having a donor of color gamma in K_j, and the cell with label h contains c_h of them.

**Lemma 2.** Let Gamma be the set of colors gamma not in J such that some h in K_j of color gamma has c_h >= 2. Then

(a) |Gamma| + N <= w;

(b) at most 2D+w vertices h of K_j with color outside J have c_h >= 1.

*Proof.* Let h, h' in K_j have different colors outside J, and let d, d' be distinct free vertices with donors h, h' respectively. Transfer the color of h to d and the color of h' to d'. The two colors differ, so both transfers can be made together. The result lies in C, has the same classes A_1,...,A_j, and leaves h and h' blank. By Lemma 1, h and h' are adjacent. Similarly, let b in K_j be free and let h in K_j have color outside J and a free recipient d different from b. After transferring the color of h to d, both b and h are blank, so they are adjacent.

(a) For each gamma in Gamma choose h_gamma with c >= 2. Distinct recipients can be chosen for any two of these vertices, and a recipient different from any given b can be chosen for one of them. With Lemma 1, the vertices h_gamma and the N free vertices of K_j form a clique.

(b) Suppose some h_0 of color gamma_0 has a free recipient d_0. A vertex h of another color with c_h >= 1 either has a recipient other than d_0, and is then adjacent to h_0, or has d_0 as its only recipient, and is then adjacent to d_0. This gives at most 2D vertices. The vertices of color gamma_0 with c_h >= 1 have disjoint nonempty sets of recipients, whose union is K_(j+1)(gamma_0) cap F. That set has at most w elements by Lemma 1. []

## 3. Correcting weights

Put g(0) = g(1) = 0, g(2) = 3/4, g(3) = g(4) = 7/8 and g(n) = 1 for n >= 5. This function is nondecreasing. For 2 <= i <= j and a set F of vertices let n_i(F) be the number of vertices of K_i cap F lying in a cell that contains at least two members of F. Define

    G*(F) = product_(i=2..j) g(n_i(F)),
    G(h)  = product_(i=2..j) g(n_i(F minus h))   (h in F),
    T     = sum_(h in K_j cap F) G(h).

For j = 1 the products are empty and T = N. Since n_i(F minus h) <= n_i(F), we have G(h) <= G* and T <= N G*. For gamma not in J, let G^+, G^+*, T^+(gamma) be the same quantities for the chain extended by gamma and its color class.

**Lemma 3.** For every phi with the prescribed classes and every real m' >= 8,

    sum_(gamma not in J) sum_(d in K_(j+1)(gamma) cap F) G(d)
      <= (w-N)(m' + 3/4) G* + 3D G* + sum_(gamma not in J) ( T^+(gamma) - m' G^+*(gamma) ).

*Proof.* Split the left side into d in cells with one free vertex and d in cells with at least two. By Lemma 2(b) and G(d) <= G*, the first part is at most (2D+w)G* <= 3D G*.

Fix gamma and let n = n_(j+1)(F). If n = 0, there are no d of the second kind, and T^+(gamma) = G^+*(gamma) = 0 because g(0) = 0. If n > 0 then gamma is in Gamma and n >= 2. Let u = 1-g. We claim

    sum u(n_(j+1)(F minus d)) <= 8 u(n) + 3/4,                           (3)

the sum being over the n vertices d in cells with at least two free vertices. Removing d lowers the count by one, or by two if its cell had two free vertices. The values are u(0) = 1, u(2) = 1/4, u(3) = u(4) = 1/8, and u = 0 from 5 on. For n = 2 the sum is 2 = 8u(2). For n = 3 there is a single cell, so the sum is 3u(2) = 3/4. For n = 4 it is at most 4u(2) = 1 = 8u(4). For n = 5 and n = 6 it is at most 6/8 = 3/4. For n >= 7 it is 0. This proves (3). Hence

    T^+(gamma) >= sum G(d) g(n_(j+1)(F minus d)) >= sum G(d) - G*(8u(n) + 3/4),

with sums over the same d. Also m'(G* - G^+*(gamma)) = m' u(n) G* >= 8u(n) G*. Therefore

    sum G(d) <= (m' + 3/4) G* + T^+(gamma) - m' G^+*(gamma).

Sum over gamma and use |Gamma| <= w-N from Lemma 2(a). []

## 4. The two-way count

Fix W and I with C(W,I) nonempty. For distinct colors alpha_i, sets A_i and x in A_1, let A be the subfamily of those phi in C(W,I) whose color classes for alpha_1,...,alpha_j are A_1,...,A_j. For a free vertex h let beta(h) = 1 if some b in I within distance two of h has H_b >= t-1, and let beta(h) = 0 otherwise.

**Lemma 4.** Let 0 < m < w and suppose that

    m' = ( m(w+2s-j-1+m) - 3D - (3/4)w ) / (w-m)                         (5)

satisfies m' >= 8. If kappa = w+2s-j-1+2m+m' is positive, then

    kappa sum_A (T - m G*)
      <= sum_A sum_(gamma not in J) ( T^+(gamma) - m' G^+*(gamma) ) + D sum_A sum_(h in K_j cap F) beta(h).

*Proof.* Give each transfer from a donor of color outside J to h in K_j cap F the weight G(h). By Lemma 1, h has at least N-1 blank neighbors. By (2) it has at least delta+N-1-j such donors.

A transfer from y to h keeps A_1,...,A_j. If it leads outside C(W,I), then H_b becomes at least t for some b in I. Only y becomes free, so b is adjacent to y and H_b was t-1. Then beta(h) = 1. There are at most k <= D transfers into h. So the total weight of transfers that stay in A is at least

    sum_A (delta+N-1-j) T - D sum_A sum_(h in K_j cap F) beta(h).

Consider such a transfer from phi to phi'. The set F minus h for phi equals F' minus y for phi', and the cells are unchanged, so G(h) computed in phi equals G(y) computed in phi'. In phi', y is a free vertex of K_(j+1)(gamma), where gamma is the color of h. The triple (phi', y, gamma) determines h and phi. So the total weight is at most the sum over A of the left side in Lemma 3. Since delta >= w+2s,

    sum_A (w+2s+N-1-j) T <= sum_A [ (w-N)(m'+3/4) G* + 3D G* + sum_gamma(T^+ - m'G^+*) ] + D sum_A sum_h beta(h).

From T <= N G* we get N m' G* >= m' T, and N T >= 2mT - m^2 G*. The latter is trivial if G* = 0, and otherwise N T >= T^2/G* >= 2mT - m^2 G*. Hence

    kappa sum_A T <= sum_A [ w m' + (3/4)w + 3D + m^2 ] G* + (the last two sums above).

By (5), w m' + (3/4)w + 3D + m^2 = kappa m. Subtract kappa m sum_A G*. []

**Thresholds.** Let m_1 = 4 sqrt(y), and while m_j < w let m_(j+1) be the m' given by (5) with m = m_j. Let J_0 be the first index with m_(J_0) >= w.

**Lemma 5.** J_0 <= sqrt(y)/2 + 2. For all j < J_0 we have m_(j+1) >= m_j >= 8 and kappa_j >= w+2s.

*Proof.* As long as j+1 <= 4 sqrt(y) and the sequence has been nondecreasing so far, we have 2 s m_j >= 2 (D/sqrt(y)) 4 sqrt(y) = 8D. Therefore

    (w-m_j)(m_(j+1) - m_j) = 2m_j^2 + (2s-j-1) m_j - 3D - (3/4)w
                           >= 2m_j^2 - (j+1)m_j + 4D >= m_j^2,

so m_(j+1) >= m_j + m_j^2/w and 1/m_j - 1/m_(j+1) >= 1/(w+m_j) >= 1/(2w). Since 1/m_1 = 1/(4 sqrt(y)) and all 1/m_i are positive, after r such steps r < 2w/(4 sqrt(y)) <= sqrt(y)/2. So J_0 <= sqrt(y)/2 + 2, which is below 4 sqrt(y). The condition j+1 <= 4 sqrt(y) therefore holds for all j < J_0. Finally m_1 > 168, and kappa_j >= w+2s-j-1+3m_1 >= w+2s. []

**Lemma 6.** Suppose E beta(h) <= B for every vertex h, where E is the average over C(W,I) and beta(h) = 0 if h is not free. Let rho = max{1, D/(w+2s)}. For a vertex x let c_x be the number of free vertices having x as donor, and c_x = 0 if x is blank. Then

    E c_x <= m_1 + D J_0 rho^(J_0) B.

*Proof.* For each prescription put E_j = max{0, sum_A (T - m_j G*)}. If m_j >= w, then T <= N G* <= w G* by Lemma 1, so E_j = 0. If m_j < w, apply Lemma 4. For fixed gamma, the family A is the disjoint union of its subfamilies with a prescribed class for gamma. A subfamily in which this class is empty contributes 0, because then K_(j+1) is empty and T^+ = G^+* = 0. So kappa_j E_j is at most the sum of E_(j+1) over the one-step extensions of the prescription, plus D sum_A sum_h beta(h).

Start with j = 1. There T = c_x and G* = 1. Sum over the color and class of x, and expand until level J_0, where all terms vanish. At depth j the error has coefficient at most D (w+2s)^(-j). For a given phi it involves pairs consisting of a color sequence (alpha_1,...,alpha_j) and a free h in K_j. Each pair gives a walk of length j from x to h through the successive labels, and the walk determines the pair. There are at most D^j such walks. Hence the total error divided by |C(W,I)| is at most sum_(1<=j<J_0) D (D/(w+2s))^j B. []

## 5. Few blanks around every vertex

Put a = 2^(-t).

**Proposition 7.** For all W, I and z with C(W,I) nonempty, Pr(H_z >= t-1 | C(W,I)) <= a.

*Proof.* Induct on |I|, for all W and z together.

*Bound on beta.* If I is empty then beta = 0. Otherwise let b in I and I' = I minus b. By induction Pr(H_b >= t-1 | C(W,I')) <= a, so Pr(H_b < t | C(W,I')) >= 1-a, and Pr(H_b >= t-1 | C(W,I)) <= a/(1-a) <= 2a. At most 1+D^2 vertices lie within distance two of h, so B = 2a(1+D^2) is valid in Lemma 6. By (7) below,

    D J_0 rho^(J_0) B <= 1,   hence   E c_x <= m_1 + 1 for all x.         (6)

This holds for every W.

*Far conditions.* Suppose first that every b in I has distance more than three from z. Consider all transfers into free vertices h of N(z). The donor is within distance two of z, so no H_b with b in I changes, and the transfers stay in C(W,I). By (2) there are at least delta H_z of them. In the resulting coloring h is a colored vertex of N(z), and the new blank vertex is one of the c_h free vertices with donor h. Therefore delta E H_z <= sum_(h in N(z)) E c_h, and

    E H_z <= mu := D(m_1+1)/(w+2s).

The same bound holds when W is enlarged by some vertices of N(z). These are not adjacent to any b in I, so the conditions H_b < t are the same for both sets. Choosing distinct free neighbors of z one at a time and moving them into W gives, for falling factorials, E (H_z)_r <= mu^r. So

    E 4^(H_z) = sum_r 3^r E(H_z)_r / r! <= e^(3 mu),
    Pr(H_z >= t-1) <= 4^(1-t) e^(3 mu) <= a/2,

where the last step is t ln 2 >= ln 8 + 3 mu, proved below as (8).

*General conditions.* Let I_far be the set of b in I at distance more than three from z. The far case applies to I_far, since |I_far| <= |I|. At most 1+D+D^2+D^3 <= 2D^3 conditions were omitted. Restore them one at a time. By induction each fails with conditional probability at most a, given the conditions already present. So all of them hold with probability at least 1 - 2D^3 a >= 1/2, by (9). Hence Pr(H_z >= t-1 | C(W,I)) <= (a/2)/(1/2) = a. []

**Numerical conditions.** It remains to prove

    2^t >= 2D(1+D^2) J_0 rho^(J_0),                                      (7)
    t ln 2 >= ln 8 + 3 mu,                                               (8)
    2^t >= 4D^3.                                                         (9)

(8): we show mu <= 4.5 Z. If y = w, then mu <= D(4 sqrt(w)+1)/w <= 4.5 D/sqrt(w). If y = D^(2/3), then w+2s >= 2Z and mu <= (sqrt(y)/2)(4 sqrt(y)+1) <= 4.5y = 4.5Z. Since 13.5/ln 2 < 19.5, (8) follows from t >= 3+19.5Z.

(7): its right side has binary logarithm at most 2 + 3 log2 D + log2 J_0 + J_0 log2 rho.

If w >= D^(2/3), then J_0 <= sqrt(w)/2+2 and rho <= D/w. With x = w/D and max_(0<x<=1) sqrt(x) log2(1/x) = 2/(e ln 2) < 1.062,

    J_0 log2 rho <= 0.531 sqrt(D) + (2/3) log2 D.

The total is at most 2 + (11/3) log2 D + log2(sqrt(D)/2+2) + 0.531 sqrt(D). This is less than 19.5 sqrt(D) <= 19.5Z at D = 1764, and the difference increases with D.

If w < D^(2/3), put q = D^(1/3) > 42. Then J_0 <= q/2+2 <= q and rho <= q, so the total is at most 2 + 10 log2 q + (q/2+2) log2 q < 19.5 q^2 = 19.5Z.

(9) follows from the same estimates, since 2 + 3 log2 D < 19.5 sqrt(D). []

## 6. Conclusion

*Proof of Theorem 1.* Take W empty. Start from the nonempty family C and impose H_z < t for one vertex z after another. By Proposition 7 each condition holds with probability at least 1-a > 0 given the earlier ones. So some phi in C satisfies H_z < t for all z. Its blank vertices induce a graph of maximum degree at most t-1, which can be colored greedily with t new colors. Hence

    chi(G) <= k+t = ceil((D+w)/2) + s + t.

Since Z > 42, s+t <= (Z+1) + (4+19.5Z) = 20.5Z+5 <= 21Z. []

*Proof of Corollary 2.* Write d = Delta+1 and omega = omega(G). If omega <= 2d/3, then g >= d/3 and Theorem 1 gives an error of at most 21 d/sqrt(cd) = 21 sqrt(d/c) <= 21 sqrt(3g/c) < 37 sqrt(g/c).

Let omega > 2d/3, that is, d > 3g. King (J. Graph Theory 67 (2011), 300-305; arXiv:0911.1741) proved that a graph with clique number greater than (2/3)(maximum degree + 1) has a stable set meeting every maximum clique. Remove stable sets one at a time, d-3g in total, keeping after i removals the bounds (maximum degree)+1 <= d-i and (clique number) <= omega-i. For i < d-3g we have omega-i > (2/3)(d-i). If the current clique number equals omega-i, use King's theorem and extend the stable set to a maximal one. If it is smaller, use any maximal stable set. A maximal stable set S contains a neighbor of every vertex outside it, so removing S lowers the degree bound by one. In both cases the two bounds hold for i+1. At the end the bounds are 3g and 2g. Note that g >= 1 forces Delta(G) >= 2 when omega > 2d/3 (if the graph becomes empty before d-3g steps, fewer than d-3g < ceil((d+omega)/2) colors suffice). Otherwise Theorem 1 with D = 3g-1 and w = 2g (g >= 1 implies D >= 2) gives

    chi(G) <= (d-3g) + ceil(5g/2) + 21*3g/sqrt(2g) = ceil((d+omega)/2) + (63/sqrt(2)) sqrt(g).

Finally 63/sqrt(2) < 44.6 and 37 sqrt(1/c) >= 37 sqrt(3/2) > 45. []

*Proof of Corollary 3.* We may take 0 <= eps < 1/2. Reed (J. Graph Theory 27 (1998), 177-212) proved that there are eps_1 > 0 and D_1 such that Delta >= D_1 and omega >= (1-eps_1)Delta imply chi <= ceil((Delta+1+omega)/2). Since omega <= Delta+1, this is at most ceil((1-eps)(Delta+1)+eps*omega). If omega < (1-eps_1)Delta, then g > eps_1 Delta, and

    (1-eps)(Delta+1) + eps*omega - (Delta+1+omega)/2 = (1/2-eps) g > (1/2-eps) eps_1 Delta,

which exceeds 21 Delta^(2/3) + 1 for large Delta. Theorem 1 completes the proof. []

## 7. Sharpness and limits

Replace each vertex of C5 by a clique of order m and join consecutive cliques completely. Then Delta = 3m-1, omega = 2m, and stable sets have at most two vertices, so chi >= 5m/2 = (Delta+1+omega)/2. The leading term of Theorem 1 is therefore attained when omega is about 2 Delta/3, and no eps > 1/2 is possible in Corollary 3.

Where the error comes from:

* The term 3D in Lemma 3, from donors with a single free recipient, forces m of order at least sqrt(D) in (5) when s is small.
* Chains use distinct colors, which loses j donors at depth j. The number of levels is about w/m, so this again requires m of order at least sqrt(w).

Both obstructions sit at the scale sqrt(D) in the linear regime. Going below sqrt(D), and in particular proving the exact rounded conjecture for growing gaps, needs an additional idea. The proof is existential and gives no efficient algorithm. Lists are not treated: the final step uses t new colors common to all vertices.

## 8. Verification

`python3 verify.py` uses only the standard library.

* Part A enumerates all maximum partial colorings of 756 small graphs that are not k-colorable. It checks Lemmas 1, 2 and 3, the donor bound (2), the transfer count behind Lemma 4 (exact equality without conditions, the stated inequality with them) and the factorial moment step, in rational arithmetic. For graphs with very many colorings the pointwise lemmas are checked on a sample of 1500.
* Part B runs recursion (5) in floating point over a grid of (D,w) up to D = 2^34 and checks Lemma 5, (7), (8), (9) and s+t <= 21Z. It also checks the boundary values used above and the comparison in Section 0.
* Part C checks the C5 blow-ups. Part D checks that weakened hypotheses fail.

These checks support the lemmas and constants. They do not replace the proof, and for the small graphs in Part A the theorem itself is trivial.
