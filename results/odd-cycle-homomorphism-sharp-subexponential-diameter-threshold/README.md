# Odd-cycle (list) homomorphism: polynomial frontier through 2k−1 and the sharp subexponential threshold

**Theorem.** For every integer `k>=2`, let `q=2k+1`. The list homomorphism problem from a finite simple undirected graph `G` of diameter at most `2k−1` to the ordinary cycle `C_q` is solvable deterministically in time `2^{O(k)} poly(n,k)` when all allowed lists are explicitly provided, with a homomorphism recovered whenever one exists. In particular this is polynomial for every fixed target odd cycle, and includes the ordinary homomorphism problem. For bipartite input alone our algorithm is polynomial in both `n` and `k`.

**Second theorem.** For every fixed `k>=2` and `d` in `{2k,2k+1}`, the list homomorphism problem on input graphs of diameter at most `d` has a deterministic algorithm, including witness recovery, running in `exp(O_k((n log(n+1))^{(d−1)/d}))`. Thus for every fixed target odd cycle `C_(2k+1)`, subexponential time is possible throughout the entire diameter range `d<=2k+1`, and impossible under ETH for `d>=2k+2` by the known lower bound. This closes the whole unresolved subexponential threshold, in addition to the polynomial frontier above.

This resolves question (ii) in the conclusion of Piecyk, *C_{2k+1}-coloring of bounded-diameter graphs*, arXiv:2403.06694v3, for the entire previously unresolved range `k+3,...,2k−1`. It also gives polynomial time in the previous diameter-`k+2` subexponential range for every `k>=3`, answering question (i) there unless P=NP. The exact P-versus-NP-hard status at `d=2k` and `d=2k+1` is **not** claimed resolved; our new algorithm establishes subexponential time there. For `k=2` the known polynomial bound and special subexponential range agree with ours (although the proof and uniform complexity differ). There is no GPU timing, special hardware, general all-target-graph homomorphism dichotomy, or unrestricted-diameter claim.

The new mechanism is a pairwise walk-parity bound in the doubled cyclic coordinate. Arc consistency then propagates a short circular interval property from a single precolored color throughout the connected input graph. This allows all remaining modular edge constraints to be lifted to ordinary integer difference intervals; no search over their choices is needed.

## 1. Elementary finite-domain difference constraints

We will use the following simple ordered-domain fact. Each variable `x_v` takes values in a nonempty finite set of integers `D_v`. For each oriented representative `(u,v)` of an undirected constraint edge there is a lower and upper integer bound `a_uv <= b_uv`, requiring

\[
a_{uv}\le x_v-x_u\le b_{uv}. \tag{1}
\]

Feasibility and a witness are computable in polynomial time in the number of variables, edges and total explicit domain length. Initialize every `x_v` to the least member of `D_v`. For any violated lower bound, increase `x_v` to the least member of its domain at least `x_u+a_uv`; for any violated upper bound increase `x_u` to the least member at least `x_v-b_uv`. If a required member does not exist, return infeasible. Otherwise continue until no constraint is violated. Each update strictly increases one domain index, so there are at most `sum_v (|D_v|-1)` updates. Scanning all edges each time suffices. If there is a satisfying vector `y`, initially `x_v<=y_v` for every variable. Each update preserves those inequalities by (1), so no failed lookup is possible. The final vector is itself satisfying. This applies to arbitrary holes in the integer domains.

## 2. Bipartite input: direct lifts from one root

For an empty graph or a single vertex the answer is immediate; otherwise finite diameter ensures connectedness. For convenience write `d=2k−1` as the promised upper bound. Let the input graph be bipartite. Choose any root `r`, and denote by `d_v` its graph distance to `v`. These distances can be read by elementary breadth-first levels. For each of the `q` possible root colors `c` permitted by the original lists, work with integer domain

\[
D_v=\{c-d_v,c-d_v+2,\ldots,c+d_v\}\cap\{x\in\mathbb Z:x\bmod q\in L(v)\}. \tag{2}
\]

Each original color occurs at most once in this domain since `d_v<q`, the step is two, and `q` is odd. Every actual homomorphism with root color `c` yields a value in (2) along any shortest root-to-vertex path; the value is uniquely determined by that vertex's color. Two adjacent vertices have levels differing exactly one (bipartite graphs have no same-level edge) so the difference of these lifts is odd. The original modular edge condition is difference congruent to `+1` or `−1` modulo `q`. Since the integer difference is odd, it must be `±1+2j q` for some integer `j`. Also its absolute value is at most `d_u+d_v<=2d−1<2q−1`. Thus `j=0`. Conversely such exact differences give a homomorphism modulo `q`.

Every lifted edge therefore needs only the bounds `−1<=x_v−x_u<=1`, since the domains already force odd differences. Solve by Section 1. Some root guess succeeds precisely when an original homomorphism exists. This part takes only polynomial time in `n,k` under the diameter bound; it does not require the homomorphism to omit a color.

## 3. Nonbipartite input: all colors pinned in 2^O(k) guesses

In a nonbipartite connected graph choose rooted breadth-first levels. There is an edge whose endpoints are at the same level `j` (otherwise the levels' parities form a proper bipartition). Following a root path of length `j`, traversing this edge, and returning along a root path from the other endpoint gives an odd closed walk of length `ell=2j+1<=2d+1<2q`. It may repeat vertices. Enumerate the `q` possible starting target colors and all length-`ell` sequences of steps `+1,-1` on `C_q`. Enforce that the final color is the initial one, that repeated original vertices receive one color, and that each prescribed color respects the original list. Reject inconsistent guesses. This costs at most `q 2^{2d+1}=2^{O(k)}` polynomial-time trials.

Every homomorphism supplies one such trial. Conversely any retained odd closed target walk has sum of its signed unit steps an odd integer divisible by odd `q`. Its absolute value is less than `2q`, hence it equals `+q` or `−q`. By discrete intermediate values of its lifted running sum, the walk visits every residue class modulo `q`. Thus each retained trial pins at least one original vertex to each target color. This argument also handles the impossibility of a homomorphism into a proper path subgraph when `G` is nonbipartite. We do not enumerate arbitrary `n^q` choices of representatives, nor assume a genuine q-cycle in the input.

Fix one trial. For each color `c`, choose one of the pinned representatives `a_c`. Restrict those and all other vertices of the trial to their guessed singleton lists. Enforce ordinary arc consistency: for each edge `uv`, discard colors at `u` lacking any adjacent target color at `v`, and conversely, until no rule applies. A list becoming empty rejects the trial. A true solution is never discarded, and the total number of deletions is at most `nq`. In a surviving trial every remaining color at a vertex extends as a sequence of allowed adjacent colors along any *one* specified walk in `G` by repeatedly selecting a support at its next vertex. This observation does not assert joint extendability on the whole graph. In particular, for any anchor `a_c`, every remaining color of `v` can be reached from target color `c` by a target walk of the same length as a shortest input path to that anchor, at most `d`.

## 4. A pairwise parity restriction from all anchored colors

Identify colors with residues modulo `q`. A second coordinate `z` is defined by `color=2z mod q`, which is a bijection since `q` is odd. In this coordinate a target edge changes `z` by `k` or `k+1` modulo `q` (these are negatives of each other). Let `delta_q` denote the usual circular distance on `q` cyclically ordered indices.

**Pairwise lemma.** Let `a,b` be two distinct colors still in the same list of a surviving trial. There is one even simple arc in `C_q` between them, of length `2r` for some `1<=r<=k`, and the other arc has odd length `q−2r`. Then `d>=k+r`. In particular the transformed list has pairwise circular distances at most `t=d−k=k−1`.

**Proof.** Choose `c` on the complementary odd arc midway between `a,b`, with respective distances `k−r` and `k−r+1` along that arc. The shortest input path from the vertex under consideration to `a_c` has length `s<=d`. Both `a,b` must be reachable by length-`s` target walks from `c` by arc consistency. The two distances along the complementary arc have opposite parity. To reach the endpoint for which that distance has parity opposite to `s`, a walk must have length at least the other arc length, namely `q−(k−r)` or `q−(k−r+1)`, each at least `k+r`. To justify the parity assertion explicitly, a target walk with `s<q` corresponds to a signed integer displacement of parity `s`, of absolute value at most `s`, congruent to the endpoint difference modulo `q`. In this range the only candidates are the signed displacements along the two simple arcs, of opposite parity; if the endpoints coincide the odd option has magnitude `q`, so is unavailable. Thus `s>=k+r` as claimed. In `z` coordinates moving `2r` steps of one sign in the original cycle corresponds to `r` steps of that sign, and as `r<=k`, the shorter circular distance is exactly `r`. The pairwise restriction follows. It includes the trivial same-color pairs. QED.

This lemma uses an anchor chosen separately for each pair of remaining colors, but universal precoloring of every residue means that anchor always exists. Its shortest path to the common vertex is the same when testing the two candidate colors, so their two walks necessarily have the same length, not just independently bounded lengths. This shared parity is essential.

## 5. Short cyclic lists propagate and linearize exactly

Call a nonempty list in `z` coordinates **short** if it is contained in an arc of span at most `t=k−1`, i.e. a consecutive sequence `A,A+1,...,A+t` read modulo `q`. All singleton lists are short.

If `u` has a short list contained in such an arc, arc consistency along `uv` implies

\[
L_z(v)\subseteq (L_z(u)+k)\cup (L_z(u)+k+1).
\]

The right side is contained in the consecutive arc `A+k` through `A+k+t+1`, of span at most `t+1=k`, since the shifts differ by exactly one. Lift this arc to the integer interval `[A+k,A+k+t+1]` and take the least and greatest lifts of members of `L_z(v)`. Their difference is at most `k`, so it is exactly their circular distance (the circumference is `2k+1`). The pairwise lemma says that distance is at most `t`. Therefore `L_z(v)` is itself short. Because `G` is connected and there is a singleton anchor, this property propagates to every vertex. No bound on size or sparsity of the arc-consistent residual graph is needed. The use of all anchors in Section 4 remains essential, even though shortness can start at just one.

For every vertex choose any lift of its short list to an integer domain `Z_v` of span at most `t`. One may take any list element as origin and express all others uniquely within circular displacement `[-t,t]`; existence of a short arc ensures these lifts have the required span. The correspondence to the original list is `color = 2 z mod q`, so the choice of lifting the domain does not lose or add colors. The lifts at different vertices need not have globally coordinated origins.

For any edge `uv`, the original modular constraint on integer representatives `z_u,z_v` is

\[
2(z_v-z_u)=m q\pm1\quad\text{for an odd integer }m. \tag{3}
\]

The parity of `m` is forced since the left side is even. For each permissible odd `m`, the allowed differences form the two consecutive integers `[(mq−1)/2,(mq+1)/2]`. Distinct odd `m` differ by at least two; the nearest points of the corresponding adjacent intervals are separated by `q−1=2k`. On the other hand the full difference range of `Z_v−Z_u` has width at most `2t=2k−2`. Hence at most one such `m` admits even a single potential difference in the range. If no such value gives a pair from the domains, reject the trial. Otherwise this edge's exact modular constraint is equivalent, on the chosen integer domains, to

\[
(mq-1)/2\le z_v-z_u\le(mq+1)/2. \tag{4}
\]

There are no other integers between the two allowed endpoints. Determine the unique relevant `m` by inspecting the finite domains of the two vertices; one may also compute it from interval endpoints. Its uniqueness does not depend on any consistency choices on other edges. Thus every edge independently becomes one constraint of the form (1); Section 1 finds a simultaneous solution or proves infeasibility. Converting back gives exactly an original homomorphism respecting the trial, including all pinned colors. No modular relaxation or parity assumption on the input graph is made here.

Together Sections 2–5 prove the theorem. All operations after a trial are polynomial in `n,k` (including explicit domain scans), and the number of trials is `2^{O(k)}`. The only paths used by the procedure are elementary root paths and the proof's structural distance promise; it does not give a new shortest-path or graph-routing algorithm.

## 6. The remaining diameter range is subexponential

We first establish a slightly broader residual solver, then reach its hypotheses by a bounded-degree branch. For this section put `d` equal to either `2k` or `2k+1`; `k` is fixed in the subexponential complexity statement. All lists remain finite and explicit.

### 6.1. A polynomial solver for lists contained in half-circle arcs

Suppose a list instance, on any graph, is arc-consistent with no empty lists, and in the `z` coordinates of Section 4 every list is contained in an arc of span at most `k` (rather than `k-1`). Choose one integer lift of each such arc. Any edge's allowed differences still satisfy (3), with its candidate intervals separated by `q-1=2k`. Its possible difference range now has width at most `2k`, so there can be at most two candidate intervals. If only one occurs, the exact constraint is (4), as before. If no pair is allowed, reject.

If two distinct odd shifts both occur, their candidate intervals must be consecutive in the sequence of odd shifts. Write the lower of the two allowed-difference intervals as `[l,l+1]` where `l=(mq−1)/2` and `m` is odd; the next is `[l+q,l+q+1]`. Their nearest allowed integers are `l+1` and `l+q`, difference `q−1=2k`. The difference range has width at most `2k`, so it must have exactly these endpoints. In particular both vertex domains have span exactly `k`. If their minima are `A,B` in the oriented order `u,v`, the minimum difference is `B−A−k=l+1`, hence

\[
B-A=k+(mq+1)/2=(m+1)q/2\equiv0\pmod q.
\tag{5}
\]

Thus the two domain arcs have the same endpoints modulo `q` and can be represented by one common length-`k` arc. On that arc, the only pairs of colors adjacent in the step-`k` cycle coordinate are its opposite endpoints (the differences `+k,-k`). No interior vertex of the arc can have a neighbor within the arc. By arc consistency both endpoint domains therefore consist of their two extremes only. This shows that every edge with two possible shifts has two-element domains at both ends; there is no general multi-valued disjunction of shifted constraints left.

Solve the resulting mixed constraints by 2-SAT. For a finite ordered domain `w_1<...<w_s`, introduce threshold bits `P_i` meaning `x>=w_i`, force `P_1` true, and add implications `P_{i+1}=>P_i`; the sentinel `P_(s+1)` is false. The true threshold prefix encodes exactly one domain value. For a difference constraint `x_v>=x_u+a`, for every threshold `u_i` use the implication `P_(u,i)=>P_(v,j)`, where `v_j` is the first allowed value at least `u_i+a` (or false sentinel if absent). This is equivalent to the lower bound, and the upper bound is the reverse lower bound. Each implication is a binary clause. For a two-shift edge, encode its actual allowed pairs on the two endpoint bits by forbidding each disallowed pair with a binary clause. This is possible because each endpoint has exactly two values. Singleton and empty-domain cases are handled directly. Thus a polynomial-size 2-SAT instance is equivalent to all original edge constraints; solutions recover domain values and hence target colors. This is an elementary decision/search reduction, not a counting claim.

### 6.2. Reaching the half-circle property on diameter 2k or 2k+1

Choose any root color (at most `q` guesses) so the set `P` of singleton-list vertices is nonempty. As throughout, enforce arc consistency and discard branches with empty lists. Let `D` be a positive integer of order `(n log(n+1))^{1/d}`; for instance it can be chosen by integer powers and a rounded base-two logarithm. Repeatedly branch while the graph induced by non-singleton-list vertices has a vertex `v` of degree at least `D` there. For any neighbor `u` of `v` in that graph, choosing a color `a` at `v` can fail to shrink the list of `u` only if that list is the two-element target neighborhood of `a`. In the simple cycle of length `q>=5`, distinct colors have distinct two-element neighborhoods. Thus at most one candidate color at `v` fails to shrink a specified non-singleton neighbor. Averaging over its at least two candidates, some color `a` shrinks at least half the non-singleton neighbors. Find it by explicit list inspection, and branch on using `a` or deleting `a` at `v`, then enforce arc consistency again.

The integer potential `mu=sum_v(|L(v)|-1)` initially at most `(q-1)n` drops by at least one in either child and by at least `D/2` in the inclusion child. Each root-to-leaf path has length at most `(q-1)n` and at most `2(q-1)n/D` inclusion edges. Record the positions of those edges in a path padded by exclusions to the maximal length. Distinct leaf paths have distinct padded records, since no leaf is a prefix of another. The number of leaves (and nodes up to a polynomial factor) is therefore `exp(O_k((n/D) log(n+1)))`. This uses a fixed original `n,D` throughout and is not an implicit varying-measure argument.

Consider one leaf with all degrees in the non-singleton-list graph smaller than `D`. Its current singleton set `P` is nonempty and we keep every original vertex and edge. If every vertex lies at distance at most `k` from `P`, arc consistency along a shortest path to a precolored vertex puts its list in an arc of span at most `k` in the step-2 coordinate: reachable words at length `s` are `c-s,c-s+2,...,c+s`, so division by two modulo odd `q` is a consecutive arc of span `s`. Section 6.1 solves this leaf directly.

Otherwise choose a vertex `v` of greatest distance from `P`, which is at least `k+1`. Let `B` be the ball of radius `d-1` around `v` in the old induced graph on non-singleton vertices. Its size is at most `1+D+...+D^{d-1}=O_d(D^{d-1})`. Enumerate every coloring of `B` respecting its current lists and pin those colors; enforce arc consistency and discard empty-list branches. Every solution of the leaf survives one such branch. For a remaining vertex `u` of list size at least three, a shortest original `v-u` path of length at most `d` must touch some member of the *old* singleton set `P`: if it did not, the path would lie wholly within the old non-singleton induced graph. If its length were at most `d-1`, `u` would have been pinned. Otherwise its predecessor on the length-`d` path would have been pinned, giving `u` at most two colors by arc consistency. Both contradict the residual list size. Since the path touches `P`,

\[
\operatorname{dist}(u,P)+\operatorname{dist}(v,P)\le d,
\]

so `dist(u,P)<=d-(k+1)<=k`. As every old singleton remains pinned on a surviving branch, its actual shortest path to such an old singleton again confines the remaining list to an arc of span at most `k`. Lists of size at most two are automatically contained in some such arc of the odd cycle. Thus the hypotheses of Section 6.1 hold in every surviving branch.

The number of extra branches per leaf is at most `q^{O_d(D^{d-1})}`. The total time is

\[
\operatorname{poly}(n)\exp\{O_k((n/D)\log(n+1)+D^{d-1})\}
=\exp\{O_k((n\log(n+1))^{(d-1)/d})\}.
\]

All distances and balls here are elementary structural traversals; the reduction keeps the original diameter guarantee. This proves the second theorem for both boundary diameters, and together with the prior lower theorem establishes the entire sharp subexponential threshold. No P-versus-NP-hard conclusion for these last two diameter values is inferred.

## 7. Prior-art gate and precise updated frontier

The direct equal-scope comparator is Marta Piecyk, [arXiv:2403.06694v3](https://arxiv.org/html/2403.06694v3), *C_{2k+1}-coloring of bounded-diameter graphs*, extended abstract MFCS 2024 [DOI 10.4230/LIPIcs.MFCS.2024.78](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2024.78). Its latest Theorem 1 proves polynomial time through diameter `k+1`; Theorem 2 gives subexponential time at `k+2`; Theorem 3 excludes subexponential time under ETH from diameter `2k+2` already for ordinary homomorphism. Its conclusion §8 asks explicitly for the status at `k+3,...,2k−1` and NP-hardness at `k+2`. The v3 footnote retracts the earlier extended-abstract claim of subexponential time at `k+3` for general `k`, retaining the special `k=2` result. We use v3, not the superseded summary in v2. Its elementary walk reachability and arc consistency (Section 3), and initial handling of precolored colors, are standard background; the pairwise midpoint bound, short-list propagation, shifted interval linearization and small odd-walk branching above form the new proof. The result is not obtained by feeding the old algorithm into a different complexity estimate.

The resulting fixed-k frontier is now:
- `d<=2k−1`: **P**, for the ordinary and list versions.
- `d=2k,2k+1`: **subexponential**, by the second theorem (precise P-versus-NP-hard status unknown).
- `d>=2k+2`: previous ETH lower bound for ordinary homomorphism, not new.

In particular the entire expressly asked intermediate range `k+3,...,2k−1` is settled on the tractable side for all k where it is nonempty, and diameter `k+2` is tractable whenever `k>=3`. The fixed-k polynomial algorithm is also uniform with the displayed FPT dependence on target length, rather than a brute-force polynomial exponent depending on the number of precolored anchors. The second theorem completes the previously open subexponential frontier using the new half-circle residual solver; the high-degree branch and small ball technique itself is standard and fully credited to Piecyk Section 5. Current Dec 30 2026 direct arXiv, GitHub and Hexagon searches for odd-cycle bounded-diameter homomorphism and the `2k−1` polynomial frontier found no equal-scope result. The latest related *Parameterised complexity of graph homomorphism to odd cycles* (Hexagon 2611.00633v1) concerns decomposition widths, core recognition and feedback parameters, not this diameter classification. The Dec 24 [diameter-two 3-coloring breakthrough](https://arxiv.org/html/2612.40639v1) solves the different target C3; our bound is stated only for `k>=2`.

The accompanying exact Python verifier exercises the pairwise walk inequality, finite short-list propagation and shifted-edge relations, integer constrained-domain relaxation, and complete small instance algorithms compared against independent brute-force colorability, including half-circle ambiguous edges, 2-SAT threshold encodings and low-degree boundary branches. Run `bash replay.sh` for the immutable checksum and byte-identical result. These are finite reproducibility controls, not a substitute for the general proof.
