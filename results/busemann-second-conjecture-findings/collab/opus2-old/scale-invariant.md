# Scale-invariant classes of G-spaces

2 January 2027. Internal draft, not externally reviewed. **Not settled: I have neither a proof that every member of a scale-invariant class is a manifold, nor an example where this fails. The second Busemann conjecture is still open.**

F is a class of pointed proper straight G-spaces of dimension n >= 5, compact for pointed Gromov-Hausdorff convergence, closed under rescaling and change of base point.

| Result | Status |
|---|---|
| Lemma 1: manifoldness in F is decided by any space in the orbit closure | proved from `../../astra/result.md`, section 8 |
| Proposition 2: a nonmanifold member has a uniform symmetry defect at every centre and scale | proved, conditional on "one symmetric point" in `result.md` |
| Lemma 3: every horofunction has a flow by lines, with a scale-free modulus | proved |
| Proposition 4: invariant measures give functions affine along **one** line | proved |
| **Theorem 5: one measure visible along n independent families of lines gives a manifold** | proved |
| Corollary 6: what a counterexample in F looks like | proved |
| Existence of the measure in Theorem 5 | **open**; this is the obstruction |

## 1. Passing to limits

For Y in F let [Y] be the closure of all its rescaled and re-pointed copies.

**Lemma 1.** If Y is not a manifold, then no member of [Y] is a manifold, and no member of [Y] contains an embedded closed n-disk.

*Proof.* A member Z of [Y] is a pointed limit of rescaled copies of Y, whose extension radii are infinite. If Z contains an n-disk, then infinitely many of the copies are manifolds by `../../astra/result.md`, section 8. QED

This is all that is needed about the index. I do not use that its value is the same for Y and Z.

**Proposition 2.** If Y is in F and is not a manifold, there is h_0 > 0 such that for every Z in [Y], every c in Z and every e > 0,

    sup { |d(R_c u, R_c v) - d(u,v)| : u, v in B(c,e) } >= h_0 e.

*Proof.* Otherwise there are Z_j, c_j, e_j with quotients tending to 0. Rescale e_j to 1. A subsequence converges to (Z,c) in [Y]. By unique prolongation in Z the reflections converge to R_c, uniformly on B(c,1). So R_c is an isometry of B(c,1/2). By Corollary 2 of `result.md`, Z is a manifold, against Lemma 1. QED

This uses only the exact theorem for one symmetric point, and no stability theorem.

## 2. Horofunctions

A *horofunction* on Y in F is a locally uniform limit h of functions d(z_j,.) - d(z_j,y_j) on members Y_j -> Y, with d(z_j,y_j) -> oo.

**Lemma 3.** Let h be a horofunction on Y.
1. Through each x there is exactly one line l_x with h(l_x(t)) = h(x) + t for all real t, l_x(0) = x.
2. P_t(x) = l_x(t) is a continuous flow on Y, and h(P_t x) = h(x) + t. So Y is homeomorphic to h^(-1)(0) x R.
3. *(Scale-free modulus.)* There is a function w(r) -> 0 as r -> 0, depending only on F, such that for every e > 0: if d(x,x') <= re, |t|,|t'| <= 2e and |t-t'| <= re, then d(P_t x, P_t' x') <= w(r) e. The same holds for the flow along the lines through a point p, parametrised by the distance from p, at points x, x' at distance >= 4e from p.

*Proof.* (1) The lines through z_j and points x_j -> x have a limit line with the stated property, since d(z_j,.) changes at unit rate along them on any bounded interval, for large j. If l and l' are two such lines through x, then for s, t > 0 we have h(l'(t)) - h(l(-s)) = s+t, so d(l(-s),l'(t)) = s+t. So l on [-s,0] followed by l' on [0,t] is a geodesic. By unique prolongation l and l' agree on t > 0, and by symmetry everywhere.

(2) The group law follows from uniqueness. Continuity follows from uniqueness and properness, since limits of lines with this property have it.

(3) If it fails, rescale e to 1 and take limits. The normalised functions d(p,.) or h converge to a function k on a member of F, which is a horofunction or a distance function from a point at distance at least 4. The points x, x' converge to one point, t and t' to one number, and the two images to points at positive distance. Both lie on lines through the same point along which k grows at unit rate. By (1), or by unique geodesics and prolongation, these lines agree. Contradiction. QED

## 3. What the affine group gives

Let S be a closed set of quadruples (Y,y,h,f), Y in F, h a horofunction, f a 1-Lipschitz function, both zero at y, closed under two operations: the zoom Z_s, which multiplies distances and functions by e^s, and T_t, which moves y to P_t(y) and subtracts constants from h and f. These generate an action of the group ax+b on a compact space.

**Proposition 4.** S carries a probability measure invariant under both operations. For almost every quadruple for any such measure, f is affine along the whole line of h through y. The same holds for finitely or countably many functions f at once.

*Proof.* The group is solvable, hence amenable. Let b(Y,y,h,f) be the integral over t in [0,1] of |f(P_t y) - 2f(P_(t+1/2) y) + f(P_(t+1) y)|^2. Let Z^k be zooming in by 2^k. By the one-dimensional energy estimate (`../../opus56/result.md`, Theorem 5.3) the sum over k >= 0 of the averages over t in [0,1] of b(Z^k T_t .) is at most an absolute constant, up to enlarging the interval of t. Integrate over the invariant measure. All terms are equal to the integral of b, so it is 0. Apply this at all rational scales and use invariance under T_t. QED

So for every Y and every f there is a member of [Y] with one line along which the limit of f is affine. This concerns one line for one h. Two facts limit its use.

- It cannot give a statement for all f at one line. In a normed space whose norm has corners, horofunctions need not be affine along every line.
- It says nothing about the parallel lines near the given one. Those go to infinity under zooming in.

To use a second horofunction k one would want invariance under both flows and the zoom. Two such flows generate a group that need not be amenable, and I know no reason for a common invariant measure.

## 4. A sufficient condition with one measure

Let Y be in F, p_1,...,p_n points of Y, and U an open set whose closure is compact and misses them. Put f_i = d(p_i,.), f = (f_1,...,f_n). Let P^i_t be the flow along lines through p_i, so that f_i(P^i_t x) = f_i(x) + t. Some p_i may be replaced by horofunctions.

**Definition.** A Borel set N in U is *invisible from p_i* if it meets every line through p_i in a set of length zero. A finite Borel measure m on U is *visible from p_i* if every set invisible from p_i is m-null.

For Lebesgue measure in a normed space this holds for every p, by Fubini. In general it says that m has absolutely continuous conditional measures on the lines through p_i.

For fixed i and j, t -> f_j(P^i_t x) is 1-Lipschitz. So the set of x where a_ij(x) = d/dt f_j(P^i_t x) at t = 0 does not exist is a Borel set invisible from p_i. If m is visible from all p_i, the matrix a(x) = (a_ij(x)) exists m-almost everywhere. Always a_ii = 1 and |a_ij| <= 1.

**Theorem 5.** Suppose that m is visible from each of p_1,...,p_n, and that det a(x) is not 0 on a set of positive m-measure. Then Y is a topological manifold.

**Corollary.** If such Y, p_i and m exist in the class [X'] of some X' in F, then X' is a manifold (Lemma 1).

*Proof of Theorem 5.* Fix small numbers r and q, with q much smaller than r, to be chosen at the end.

*Good sets.* There are an invertible matrix A, chosen from a fixed countable set but depending on q, with |A^(-1)| <= C_0, C_0 independent of q, a number t_0 > 0 and a Borel set G_0 with m(G_0) > 0 such that for x in G_0, |t| <= t_0 and all i, j

    |a_ij(x) - A_ij| <= q,     |f_j(P^i_t x) - f_j(x) - a_ij(x) t| <= q|t|.

To see this, first fix a set of positive measure where |a^(-1)| <= C_0/2, then use Egorov's theorem.

If G is Borel, the set of x in G for which t = 0 is not a Lebesgue density point of {t : P^i_t x in G} is invisible from p_i, by Lebesgue's theorem on each line. So it is m-null. Applying this and Egorov's theorem n times, we get Borel sets G_n in G_(n-1) in ... in G_0 of positive measure and t_1 > 0 such that for x in G_k, all i and 0 < e <= t_1,

    length { t : |t| <= e, P^i_t x not in G_(k-1) } <= q e.                            (1)

*The grid.* Fix x in G_n. For small e consider the points v = (v_1,...,v_n) of a grid in [-e,e]^n with step re. Let a path start at x_n = x. For i = n, n-1, ..., 1 choose s_i with |s_i - v_i| <= 2qe, |s_i| <= e, depending only on v_n,...,v_i, such that x_(i-1) = P^i_(s_i) x_i lies in G_(i-1). This is possible by (1), since x_i is in G_i. Put g(v) = x_0.

*Values.* On leg i, f changes by s_i times the i-th row of A, up to 2qe in each coordinate. So

    |f(g(v)) - f(x) - vA| <= C q e,   C = C(n).                                        (2)

*Edges.* Let v, v' be neighbours in the grid, including diagonal neighbours. Their coordinates differ by at most re, so s_i and s'_i differ by at most (r+4q)e. Put D_i = d(x_i,x'_i)/e. Then D_n = 0, and by Lemma 3(3) D_(i-1) <= w(max(D_i, r+4q)). Hence

    d(g(v),g(v')) <= w_1(r+4q) e,                                                      (3)

where w_1 is an n-fold composition of max(w,id). It depends only on F and n, and tends to 0 at 0.

*Conclusion.* The map H(y) = (f(y) - f(x)) A^(-1) is Lipschitz with a constant L = L(n,C_0). By (2), |H(g(v)) - v| <= C' q e with C' = C'(n,C_0). Choose r, then q, so small that the grid, triangulated in the standard way, and the numbers in (2) and (3) satisfy the conditions of the single-mesh criterion on the ball of radius e (`../../neon-full/result.md`, Theorem 2, part 2): with its constant d_n, mesh <= d_n e/6, |H(g(v)) - v| < d_n e/6, edges < d_n e/(6(n+1)L). Only e remains to be small. All g(v) lie within ne of x. So the criterion applies in a fixed ball about x, and Y is a manifold. (Take a triangulated neighbourhood of the ball inside the cube, or start with a slightly larger cube.) QED

*Remarks.*
1. **Comparison with Theorem 5.3 of `../../opus56/result.md`.** There one needs a doubling measure of full support and a uniform bound (AC) on concentration at all scales, for all centres. Here m may have small support, nothing is uniform in the scale, and only n centres occur. In exchange one needs det a not 0, and the conclusion is that Y is a manifold, not that some tangent is normed.
2. **Where scale invariance is used.** Only in (3), through Lemma 3(3). The theorem holds in any G-space, inside a normal ball, if the flows P^i satisfy this modulus near x at a sequence of scales e -> 0.
3. **The determinant.** It is not 0 if |a_ij| < 1/(n-1) for all i different from j. It cannot be omitted in the argument. In the Heisenberg group (not a G-space, by `dimension.md`) Haar measure is visible along all families of parallel horizontal lines, and the matrix has rank at most 2 in dimension 3.
4. **Nonsingular flows suffice.** If P^i_t maps sets of positive m-measure to sets of positive m-measure, for small t and where it is defined, then m is visible from p_i. Indeed, if N is invisible, Fubini gives m{x : P^i_t x in N} = 0 for almost every t, so m(N) = 0. For an Ahlfors regular member of F, Hausdorff measure is the first candidate.

## 5. What a counterexample in F looks like

**Corollary 6.** Let Y in F be a nonmanifold, and let U and p_1,...,p_n be as above, in any member of [Y]. Then every finite Borel measure m on U is concentrated on a union

    N_1 ∪ ... ∪ N_n ∪ D,

where N_i is invisible from p_i and, for the part of m outside the N_i, det a = 0 on D.

*Proof.* Let b be the supremum of m(N) over Borel sets N invisible from p_i. A countable union of invisible sets is invisible, so b is attained by some N_i, and m restricted to U - N_i is visible from p_i. Restrict m to the complement of N_1 ∪ ... ∪ N_n. This is visible from every p_i. By Theorem 5 and Lemma 1, det a = 0 almost everywhere for it. QED

So a counterexample has two possible reasons, for each n-tuple and each measure:

- **(Singular)** the measure sits on sets that the lines through one of the p_i do not see. In R^n with Lebesgue measure this is impossible by Fubini. It is the Nikodym-type configuration of the question, in exact form.
- **(Degenerate)** the distance functions from p_1,...,p_n have dependent derivatives along the n families. This is the Carnot-type behaviour. It is excluded for homogeneous members by `dimension.md`, Theorem 2. I have no proof for other members.

## 6. Answers to the four suggestions

**1. Uniform violation.** Correct. Lemma 1 gives the passage to limits and Proposition 2 the uniform constant.

**2. Does uniform unique prolongation exclude the Nikodym configuration?** I could not show this, and the modulus alone looks too weak. It is a modulus of continuity at each scale. Such control is compatible with singular maps: a quasisymmetric homeomorphism of R satisfies a scale-free modulus in both directions and can be singular with respect to Lebesgue measure (Beurling-Ahlfors). This is an analogy about maps, not a G-space. To exclude (Singular) one has to use more of the metric than Lemma 3(3).

**3. The affine group.** It gives Proposition 4, and nothing for a second line family. The exact failure is at the corners of the path in the proof of Theorem 5. After a leg in direction j one arrives at a point that is typical for the lines of family j. One needs it to be typical for family i, at the same scale.

- *Random walks do not repair this.* Move along a randomly chosen family i by a random time with bounded density, and let m be a stationary measure on a compact space of configurations. Then m is the average of its images m_i under the n kinds of steps. Each m_i is visible along family i, but nothing makes m_i visible along family j.
- *Maximal entropy.* An invariant measure for one family is carried by a closed union S of lines. If dim S = n then S has interior, because Y is a homology n-manifold, and one can zoom into it. I found no argument that bounds the topological dimension of S from below.
- *The midpoint argument* of `dimension.md` removes homogeneous degenerate examples. It uses a transitive group, through the involution b -> b^(-1)z, and I see no replacement for it in a general member of F.

**4. Approximate symmetries.** In F they add nothing to the exact ones. By compactness an approximate symmetry with small enough constant produces a member of [Y] with an exact one. Proposition 2 is an instance.

## 7. The exact open statement

> **(V)** Let F be a scale-invariant class of straight G-spaces of dimension n >= 5 and Y in F. Is there a member Z of [Y], n points or horofunctions of Z, and a nonzero finite measure on an open set of Z that is visible from all of them, with det a not 0 on a set of positive measure?

A yes proves that all members of F are manifolds, by Theorem 5. So (V) is sufficient for the claim. I do not know whether it is necessary: for a member that is a manifold, but whose metric is not differentiable in any sense, I cannot produce such a measure.

The weakest assumption on F under which I can prove the claim is therefore: **every orbit closure [Y] contains one member with one measure as in (V).** It holds if [Y] contains a normed space. In that case take Lebesgue measure and the linear horofunctions given by the derivatives of the norm at n points of differentiability u_1,...,u_n. The derivatives span the dual space, since otherwise the norm would be constant along a line. So the u_j can be chosen one after the other such that they and their derivatives are both linearly independent, and then det a is not 0. But here Lemma 1 already applies, so this is only a consistency check.

Two intermediate questions seem to be the natural next steps.

1. Two families. Is there in every [Y] a measure visible along the lines of two different horofunctions h and k? For one family such measures always exist: spread any measure along the flow for a short time.
2. Degeneracy. Suppose m is visible from almost every point, for a measure on points with full support. Must the rank of the kernel (p,q) -> a_pq(x) be at least n in a G-space? The Heisenberg group shows that this has to use a topological property such as contractible lenses.

## 8. Dependencies

- `../../astra/result.md`, section 8 (disks in limits), and the small-fibre theorem behind `../../neon-full/result.md`, Theorem 2.
- `result.md`, Corollary 2, for Proposition 2 only. Theorem 5 and Corollary 6 do not use L-theory beyond Quinn's index.
- `../../opus56/result.md`, the one-dimensional energy estimate in Theorem 5.3, for Proposition 4 only.
- No computation was run.
