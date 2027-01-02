# Scale-invariant classes and odd spheres: the bet did not succeed

2 January 2027. Internal draft, not externally reviewed. **The conjecture for scale-invariant classes F is not proved here, and no candidate counterexample, not even an exact configuration for one, is given.** This note records where two attempts to combine visible measures with odd spheres stop, and one mechanism that is still open. It does not show that the combination is impossible.

Notation as in `../coord-lead/odd-spheres.md` (Theorem Q) and `scale-invariant.md`. X has dimension k+1, k even, and I = I(X).

## 1. One way of thickening an odd sphere is unconditional, and costs the factor I

Theorem Q needs a k-dimensional sphere of pairs on which Phi has motions in v for all w. If one takes **all** pairs, the motions exist in every G-space.

**Lemma 1.** Let B = B(c,alpha), w a point with |w| > alpha, and S' = {(x,y) in B x B : x != y}, with the swap. Put Phi(w,(x,y)) = d(w,x) - d(w,y).
At every zero of Phi(w,.) there is a motion in S', with w fixed, that lowers Phi strictly, and one that raises it.

*Proof.* On B the function d(w,.) has a unique minimum p, the point of [c,w] with |p| = alpha: d(w,x) >= |w| - |x| >= |w| - alpha, with equality only for x on [c,w] with |x| = alpha. Let x be in B, x != p. Move x towards w, and project radially to B if the point leaves B. The projection moves it by at most the time t. Equality would put c, x, w on one line in this order with |x| = alpha, that is x = p. So d(w,x) drops strictly.

If d(w,x) = d(w,y) and x != y, neither is p. Moving x lowers Phi, moving y raises it. QED

So condition 1 of Theorem Q holds here with no hypothesis. What fails is that S' has dimension 2k+2 and not k. To cut it down one has to fix the midpoint. One way to do this without transversality is a cap product in L-homology. Here it is computed for one such class, with both distances equal to r.

**Theorem 2.** Let W = {(w,x,y) : d(w,x) = d(w,y) = r, r in J}, w in a small ball B_0 about c, J an interval of small positive numbers, T(w,x,y) = (w,y,x), and m(w,x,y) the midpoint of x and y. Everything lies in a normal ball. In every G-space:
1. W is a homology manifold and W -> (w,r) is Z-smooth and proper, with fibre S(w,r) x S(w,r) and T the swap.
2. Let u be a generator of H^(k+1)(B_0, bd B_0; L) = L_0 = Z[1/2], and theta the class of W with the form x ∪ T^*y. Then the image of theta ∩ m^*u in L_(2k), after removing the interval factor J by suspension, is ± 2I.

*Proof.* (1) With w fixed, moving x along [w,x] changes d(w,x) at unit rate, and likewise for y. So (w,x) -> (w,d(w,x)) is smooth, with fibre a sphere. W is the fibre square.

(2) The midpoint map m is T-invariant. Join it to the projection to w by the point m_t of the segment [w,m], which is also T-invariant. For r in a compact part of J and m_t near c, all coordinates stay in a compact set. So m^*u may be replaced by w^*u. (J is taken much smaller than B_0 and u supported near c.) By (1) the pushforward of theta to B_0 x J is the class of the locally constant form of S x S with the swap, tensored with [B_0 x J]. That form has signature 2, because on H^k(S x S) it is the identity matrix up to sign. So the pushforward is ± 2[B_0 x J]. The class [B_0 x J] is I times the generator, since I is the local index of the fundamental class (`../opus3/divisibility.md`, section 1, "Fundamental class"). Pairing with u gives ± 2I. QED

**Consequence.** The value is visibly divisible by I, so this class gives no contradiction for any I. Compare:

| Cut by the midpoint | Value of s | Divisible by I | Hypothesis |
|---|---|---|---|
| geometrically, m = c (Theorems P, P', Q) | ±2 | yes, if smooth over w | motion with the midpoint fixed |
| by the cap product with m^*u (Theorem 2) | ±2I | yes | none |

For this construction the difference between the two rows is exactly the hypothesis of a motion with fixed midpoint. Theorem 2 treats one class only. I expect the same for other constructions in which x and y move separately, because each extra point variable brings its own fundamental class and so a factor I in the value. **That is a heuristic. I have not computed any other variant**, in particular not averaging over centres, several base points, or the capped version of Theorem P'.

## 2. What one family of lines can and cannot do

**Lemma 3 (what fails).** Let l be a line in a member Z of F, and suppose that f_w = lim (d(w_i,.) - d(w_i,l(0))) is affine along l with slope a(w). For the pairs (l(s+e), l(s)) the limit of Phi is a(w) e, for every s. So for all w with a(w) = 0 it vanishes identically, and sliding the pair along l gives no motion in the limit.

These are exactly the w for which condition 1 is needed. So the affine limits supplied by Proposition 4 and by visible measures in `scale-invariant.md` are empty there. Zooming in removes the information that is required, which is of second order along l. So affine limits along the line that carries the pair do not give condition 1 there. Other uses of visible measures are not excluded.

**Lemma 4 (what works).** Let l be a geodesic and suppose that for every w in the shell V the function g_w(s) = d(w,l(s)) is *strictly peakless* on the segment used: it is strictly decreasing, then strictly increasing (one part may be empty). Then for fixed e > 0 the function s -> g_w(s+e) - g_w(s) has at most one zero and changes sign from - to + there. So sliding the pair (l(s+e), l(s)) is a two-sided motion, **the same one for all w at once**.

*Proof.* If g_w(s) = g_w(s+e), the minimum lies strictly between. A small slide to the right raises g_w(s+e) and lowers g_w(s). So the difference increases strictly through every zero, and there is at most one zero. QED

This is a true one-family motion. It uses convexity of balls along l only, and not differentiability.

It suggests a wall. This is Construction 3.2 of `../coord-lead/odd-spheres.md` with the band stretched to a product; the new part is Lemma 4. Cut L = S(c,e) along a closed R_c-invariant separating set Sigma, which must be bicollared and such that the result is still a compact ENR homology manifold, and insert Sigma x [0,e], with the pair (g_v(s), g_v(s-e)) over (v,s). Inside the inserted part Lemma 4 gives condition 1, if the lines through c with direction in Sigma are strictly peakless for all w in V. On the two halves of L the pairs are (v,c) and (c,R_c v), and Lemma 3.1 of that note applies.

**The gap is the rim** Sigma x {0,e}. At v in Sigma, s = e, one needs, for the motion, at least that the set

    { v' in L_+ : d(w,v') >= d(w,c) }

is locally acyclic at v, uniformly in w, where L_+ is the closed half bounded by Sigma. This involves three functions at v: the distance from c, the distance from w, and the function that defines Sigma. In general G-spaces such triples can fail (`../opus2/distance-charts.md`). A thin wall with a steep function q instead of an inserted product does not avoid this. The gain from sliding has no linear lower bound in general, so I cannot make it dominate the change of line at all small times. Condition 2 of Theorem Q is not checked for the wall either.

## 3. Status for F

| Statement | Status |
|---|---|
| Every member of F is a manifold | **open** |
| Lemma 1, Theorem 2, Lemmas 3 and 4 | proved (Theorem 2 depends on the L-homology set-up of `../opus3/divisibility.md`) |
| Wall of peakless lines satisfies conditions 1 and 2 | **open**: condition 1 at the rim, condition 2 everywhere |
| F contains a member with enough peakless lines through one point | **open** |

If the rim and condition 2 can be handled, the remaining question for F is:

> **(W)** Is there a member Z of [Y], a point c and a scale e such that the directions v in S(c,e) whose lines are strictly peakless, for all w in a shell about c, contain a closed bicollared R_c-invariant set separating v from R_c v for every v outside it?

(W) asks for a set of directions of dimension k-1 at one point, but for only one property of each line, and that property is convexity and not differentiability. In it each part of the sphere uses one family. I have no argument that F contains even one such line.

Recommendation, as a judgement and not a theorem: before spending more on thickening, compute the value first and check whether it carries the factor I, as in Theorem 2.
