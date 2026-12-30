# Maximum linear arrangement on trees: sharp radius-two/radius-three complexity frontier

**Theorem.** For a finite simple unweighted tree, deciding whether its (unrestricted) maximum linear arrangement value is at least a supplied integer threshold is NP-complete, already on trees of radius at most three (diameter at most six). On trees of radius at most two, the exact unrestricted optimum and a witnessing arrangement are computable in polynomial time. Thus the fixed-radius complexity threshold is sharp, unless P=NP. The reduction uses ordinary explicit trees, polynomially many vertices, and an integer threshold bounded by a polynomial in the output order. There are no edge weights, constrained arrangements, numeric encodings, or actual hardware claims.

## 1. Scope and prior art

Alemany-Puig, Esteban and Ferrer-i-Cancho, [*Maximum linear arrangement: exact algorithms for specific classes of graphs and approximation algorithms for wide classes of graphs*, J. Combin. Optim. 52:16, August 2026](https://link.springer.com/article/10.1007/s10878-026-01454-z), §§1, 4 and 5, survey the unrestricted tree problem; they give efficient methods for bipartite arrangements, paths, spiders, 2-linear trees and the 1-thistle restriction, not a polynomial algorithm for arbitrary trees. Their §4 discussion credits de Vos and Nurse with a degree-dependent exponent for all trees. See also their [earlier manuscript arXiv:2312.04487v3](https://arxiv.org/html/2312.04487v3), especially §§2–4 (level signatures and bipartite/non-bipartite optimization), and the [authors' 2024–25 seminar](https://gapcomb.upc.edu/en/seminar-en/archive/archive-limda-seminars/2024-25-limda-seminar), which explicitly distinguishes the known polynomial tree minimum problem from the unresolved maximum problem. Das and Needleman, [*Maximal Linear Arrangement is NP complete on Bipartite Graphs*, arXiv:2610.12613v2, November 6, 2026](https://arxiv.org/abs/2610.12613), settle ordinary bipartite graphs, not trees. [arXiv:2612.36537v1, December 22, 2026](https://arxiv.org/abs/2612.36537) studies extremal values on unicyclic graphs, not exact optimization of a supplied tree. The present reduction is independent of those hardness constructions. Current arXiv/2026 and GitHub title searches found no equal-scope tree complexity theorem. The signed orientation/level-signature viewpoint is standard; the point here is an explicit amplified degree-tail encoding with a normalization argument on connected unweighted trees, and the exact fixed-radius dichotomy.

The NP-complete source is **restricted exact cover by three-sets (RXC3)**: a universe of size `r=3k` and `r` indexed triples, each element occurring in exactly three triples. The number of triples follows by counting incidences. Use Gonzalez, [*Clustering to minimize the maximum intercluster distance*, TCS 38 (1985), Appendix A, Theorem A.1](https://sites.cs.ucsb.edu/~teo/papers/TCS-ktmm.pdf). Only this discrete decision theorem is needed. The input is an explicit finite family of ordinary sets.

## 2. Orientation, levels, and local improvement

For an orientation of a graph on `n` vertices define `b_v = indeg(v)-outdeg(v)` and

```
S(b) = sum_{u<v} |b_u-b_v|.
```

The sum of the actual `b_v` is zero. For any numbering `pi`, the oriented linear form is `sum_v pi(v)b_v`. Sorting the `b_v` increasingly maximizes this linear form, with value `S(b)/2` (expand the pair differences and use zero sum). For that numbering the sum of absolute differences over edges is at least the oriented linear form. Conversely, orienting each edge from the earlier endpoint to the later endpoint of any numbering makes its linear form exactly its arrangement cost. Therefore

```
MaxLA(G) = (1/2) max_{orientations} S(b).                  (1)
```

This works without any consistency assumptions on a tentative orientation.

For *any* integer vector, including a virtual vector which need not have zero sum, set for integer `t>=1`

```
P_t = # {v: b_v >= t};   N_t = # {v: b_v <= -t};
M_t = P_t+N_t;           D_t = P_t-N_t.
```

Counting the unit intervals separating two entries gives

```
S(b) = sum_t [P_t(n-P_t)+N_t(n-N_t)],
2 S(b) = sum_t (2 n M_t-M_t^2-D_t^2).                    (2)
```

The upper limit can be the maximum degree for actual orientations or for the virtual vectors below. The sum of the `D_t` is the sum of the entries. Also, for vectors on the same vertex set,

```
|S(b)-S(b')| <= (n-1) sum_v |b_v-b'_v|.                 (3)
```

We use two elementary strict improvements. If two coordinates with fixed sum are replaced by two coordinates whose closed interval strictly contains the old interval, the contribution of the pair to `S` increases. Their joint contribution against any other fixed coordinate does not decrease: for any real `z`, the sum of the two absolute distances from `z` is convex under such a spread. This proves:

* **Leaf normalization.** If `v` has a leaf neighbor, an orientation maximizing `S` has `b_v` nonzero and all its leaf edges aligned with its sign: incoming when `b_v>0`, outgoing when `b_v<0`. Indeed, suppose `b_v=b>=0` and a leaf edge is outgoing. Its leaf has level `+1`; reversing it replaces `(b,+1)` by `(b+2,-1)`, a strict spread even for `b=0`. Reverse all signs for `b_v<=0`. If `b_v=0`, either type of incident leaf yields a strict spread in one direction. For a tree of two vertices the assertion holds directly.
* **No doubly misaligned edge.** If two endpoints carry opposite nonzero level signs, their edge must be oriented so that it agrees with both signs in a maximizing orientation. Otherwise reversing it increases the positive level by two and decreases the negative level by two, a strict spread. The same proof allows an endpoint of level zero to be assigned either sign for this statement if the adjacent nonzero endpoint has the other sign.

At a vertex of nonzero level, call an incident edge a mismatch when its contribution (`+1` incoming, `-1` outgoing) is opposite the vertex level sign. With `j` mismatches, the absolute level is `degree - 2j`.

## 3. NP-complete reduction at radius three

### 3.1 Parameters and physical tree

Let the RXC3 elements be `e=1,...,r` (`r>=3`), the sets be `E_1,...,E_r`, and put

```
s = 2(r+1)
p_e = 4+2e;        q_e = 4+2r+2e;        K = 4+4r
C = s[(K+3)(2r+1)+3]
Q = 20(K+5)(C+s+1)+C+1
M = 100(s+1)(Q+K+4)
L = 10(K+5)(C M+s+1).
```

All are positive integers polynomial in `r`. The large absolute constants only separate elementary estimates. Make two adjacent anchor vertices `A,B`, each with `L` private leaves. Attach `s` separate gadget hubs to `A`, each by a single edge. There is one data gadget for every set `E_i`, one data gadget for the bias with occurrence set all `r` elements, and a distinct companion for each of those `r+1` data gadgets. A companion has no occurrences.

Every gadget starts with the same baseline:

* For each element `e`, attach `M` direct spoke vertices of degree `p_e` and `M` direct spoke vertices of degree `q_e-1` to its hub. A direct spoke of degree `d` is made with precisely `d-1` fresh private leaves.
* Attach `M` additional direct guard spokes, each of degree `K+2` (same private-leaf rule).
* There are `J=(2r+1)M` spokes, and the hub has `J+2` fresh private leaves in addition to the spokes and its edge to `A`. Hence every hub has degree `H=2J+3`, strictly greater than `K+2`.

For each occurrence of `e` in a data gadget, change **all** its `M` spokes of degree `p_e` to degree `p_e-1` (one fewer private leaf each), and change all its `M` spokes of degree `q_e-1` to degree `q_e` (one extra private leaf each). The companions remain baseline. This is simply the literal construction of the final degree list, not a modification to a preexisting tree. The two opposite degree changes preserve the number of vertices. Every spoke has degree at least five. All vertices other than `A,B` and their private leaves are called the gadget bank, of order `N_c`. Each gadget has at most `(K+2)J+(J+2)+1 = (K+3)J+3` vertices. Thus

```
N_c <= C M,   n = 2L+2+N_c,   n-1 <= Q M,
L > 10(N_c+s+1),             M^2 > s+4s(n-1).           (4)
```

The inequalities follow by substitution, using `M>=1`. In particular `L-s-1` is strictly greater than the maximum degree of any gadget-bank vertex (which is at most `N_c`). The tree is simple, connected, and has depth at most three from `A`. All multiplicities are expanded ordinary vertices and edges; the construction is polynomial time in the size of the RXC3 input. Define

```
M_t^0 = # {v: degree(v) >= t},
U = sum_t (2 n M_t^0-(M_t^0)^2),
threshold T = ceil((U-M^2)/4).                          (5)
```

These are integer counts on the physical tree. They can be computed by scanning degrees. In particular the threshold is polynomially bounded in `n` (indeed `U <= 2n sum_v degree(v) < 4n^2`). A negative threshold would be immaterial but the separation below already implies the correct decision on both input types.

### 3.2 Normal form in any optimum

Take an orientation maximizing `S`. Every hub, spoke, and anchor has private leaves, hence has a nonzero sign and normalized leaves by §2. (The gadget hubs have more private leaves than non-leaf neighbors; the anchors have much more.) Every edge between opposite signs aligns with both, again by §2. An edge between equal signs mismatches exactly one endpoint.

**The two anchor signs are opposite.** If they agree, reverse all signs if necessary to make them positive. Each anchor leaf is then negative. Reflect the entire private star of `B` (its center and `L` leaves) and reverse its internal edges; set `AB` to align at both endpoints. Originally `AB` mismatched one endpoint; after reflection, that endpoint's absolute level increases by two and all other absolute levels stay the same. First compare to just reflecting the vector on `B`'s star without these final magnitude changes. All its internal pair distances are unchanged. The `L` leaves at `A` versus the `L` leaves at `B` gain `2L^2` in `S`; the two centers' mutual contribution does not decrease. The center-leaf pairs between the stars lose at most `4L` in total. The cross contribution from the reflected star to the gadget bank can decrease by at most `2 L N_c + 2(L+1)N_c` by the triangle inequality, since `|b_B|<=L+1`. The final extra two units of absolute level at the one mismatched anchor can only increase distances: the new signs are opposite, and both centers have magnitudes at least `L-s-1 > N_c`. The net gain is strictly positive by (4), a contradiction. WLOG take `A` positive and `B` negative henceforth.

**Every internal hub-spoke edge aligns with both signs.** It suffices to rule out equal signs on such an edge. If one occurs, reverse the spoke and its private leaves (reverse all its internal leaf edges) and orient the hub-spoke edge to agree with both resulting signs. The sole previous mismatch disappears; one endpoint's absolute level increases by two, the other stays constant, and all other absolute levels stay constant. All gadget-bank levels are nonzero before and after this change. Their cross contribution against the two anchor centers is constant, since one center is positive and the other negative and both have larger magnitude than any bank level. Their cross contribution against the `L` leaves of each anchor is `2 L sum_{v in bank} max(1,|b_v|)`, which **increases by exactly `4L`**. Within the bank, the total coordinate variation is at most `2 sum_{v in flipped spoke star} degree(v)+2 = 4d <= 4(K+2)`, where `d` is the spoke degree; the extra two includes the possible change at the hub. By (3) restricted to the bank, the loss there is at most `4(K+2)(N_c-1) < 4L`. Thus the change strictly increases `S`, contradiction.

Consequently there is no internal mismatch within any gadget in an optimum. The sign of a hub fixes that of its spokes (opposite) and its private leaves and their leaves. The only possible mismatches are on the `s` connector edges from `A` to gadget hubs; on each at most one endpoint mismatches. For every choice of hub signs, such an actual orientation can conversely be realized by orienting all internal edges and the opposite-sign edges in the aligned way and choosing either endpoint to mismatch for a same-sign connector. The chosen `J+2` hub leaves and `L` anchor leaves ensure the designated signs remain their actual signs. This proof uses neither a relaxed orientation nor an assumption about an optimal arrangement being bipartite.

### 3.3 Virtual degree profiles and exact cover

For a normalized orientation, introduce the virtual signed degree vector `b^0_v = sign(b_v) degree(v)`. It need not have zero sum, but (2) holds for it. It has `M_t=M_t^0`. Each connector mismatch changes exactly one level by two units relative to this virtual vector, all other levels unchanged. Thus by (3),

```
|2 S(b)-2 S(b^0)| <= 4 s(n-1).                          (6)
```

All virtual coordinate values and their tail differences have direct physical meanings. For one baseline gadget whose hub sign is `+1`, denote the signed tail difference at level `t` by `F_t` (when computing degrees include the connector at the hub). Reversing all its signs gives `-F_t`. At each ordinary spoke, the spoke center has sign minus and its private leaves sign plus. Lowering its degree from `p_e` to `p_e-1` removes one contribution of `-1` at precisely `t=p_e` among thresholds `t>=2`; raising a spoke from `q_e-1` to `q_e` adds one `-1` at precisely `t=q_e`. The leaf count changes cancel at `t=1`, and the hub is unchanged. For occurrence set `E` and sign `sigma`, the **actual virtual-degree count** of the gadget therefore equals

```
sigma F_t + M sigma sum_{e in E}( 1[t=p_e]-1[t=q_e] ).   (7)
```

The guard threshold is `t=K+1`. Only the hub and `M` guard spokes contribute there, so `F_{K+1}=1-M`, and there is no occurrence contribution. The anchor virtual contributions cancel at every `t<=L+1`; at `L+2,...,L+1+s` their tail difference is `+1`, and zero thereafter. All bank degrees are less than `L+1`.

Let `sigma_i` be the data-hub sign for set `E_i`, let `tau` be the bias-hub sign, and let `W` be the sum of signs of all `s` hubs including companions. Since `s` is even, `W` is even. By (7), in the bank threshold range the total `D_t^0` is

```
W F_t + M sum_e (sum_{i:e in E_i} sigma_i + tau)
                          * (1[t=p_e]-1[t=q_e]).       (8)
```

Suppose first that the exact cover exists. Take `sigma_i=+1` on selected sets and `-1` otherwise, choose `tau=+1`, and choose each companion sign opposite its data gadget. Then `W=0`. Every element has exactly one selected occurrence, and exactly three occurrences total, so all parentheses in (8) vanish. The only nonzero virtual tail differences are the `s` anchor levels just described, each of value `+1`. For the corresponding actual orientation of §3.2, equations (2) and (6) imply

```
2 S(b) >= U-s-4s(n-1) > U-M^2.                          (9)
```

Conversely suppose there is no exact cover. Every optimal orientation is normalized. If `W!=0`, the guard tail difference is `(1-M)W`; its square is at least `4(M-1)^2 >= 2M^2` as `M>=4`. If `W=0`, not all the parentheses in (8) can vanish: with `tau=+1` the positive data signs would give an exact cover, and with `tau=-1` the negative ones would give an exact cover. Because the three incidence signs plus `tau` have even integer sum, some parenthesis has absolute value at least two. The levels `p_e,q_e` are all distinct, so at least one such tail has square at least `4M^2`. In either case `sum_t (D_t^0)^2 >= 2M^2`. Equations (2), (6), and (4) yield for every optimal actual orientation

```
2 S(b) <= U-2M^2+4s(n-1) < U-M^2.                       (10)
```

By (1), the unrestricted optimum is `max 2 S / 4` and is an integer. The threshold (5) separates (9) from (10) (strict inequalities, including when the rational dividing value is integral). This proves NP-hardness on radius-at-most-three trees. Membership in NP follows from the literal numbering and summing the edge lengths. In particular the hardness does not depend on weighted edges, labels of vertices, a compact representation, or a particular arrangement constraint.

## 4. Polynomial exact radius two

The one-vertex and two-vertex cases are trivial. Otherwise choose a radius-at-most-two center `a`, so every neighbor is either a direct leaf or a spoke with at least one private leaf; write `l` for the number of direct leaves, `m_d` for the number of spokes of degree `d>=2`, and `D_a=l+sum_d m_d`. Knowing such a center is not a promise required of the algorithm; it can be found in polynomial time by testing distances.

At a maximizing orientation reverse all signs if necessary so that the root level is nonnegative, assigning its sign positive also if it is zero. The leaf lemma handles direct leaves and the leaves at every spoke. A root-spoke edge between the root sign and an opposite sign may not be doubly misaligned by §2, including the zero-root case. Therefore each spoke has one of the following three physical forms:

| Form | Spoke level | Its `d-1` leaf levels | Mismatch at root |
|---|---:|---:|---:|
| `N` | `-d` | `+1` | no |
| `P` | `+d` | `-1` | yes |
| `R` | `d-2` | `-1` | no |

Form `R` represents the edge pointing from the spoke to the root, while the spoke's private leaf edges point towards the spoke. For `d=2` this may give zero level, which we permit in the search as a valid orientation; it is not needed in a maximizing orientation by the leaf lemma. Form `N` has all edges pointing away from the spoke. Form `P` has all edges pointing towards the spoke. All `l` root leaves point towards the root. When there are no direct leaves there is nothing to normalize there.

Fix `h` in `0,...,floor(D_a/2)`, the number of form `P` spokes, so the root level is known: `b_a=D_a-2h`. Process integer degree thresholds `d` in descending order from `max(D_a,max spoke degree)` through two (zero multiplicity where absent). Use a dynamic-programming state of five nonnegative counters: cumulative counts `(N,P,R)` of the three forms from previous groups, the count `r_prev` of form `R` in degree `d+1`, and `L_+` the cumulative number of positive private leaves. Initially all are zero. At degree `d`, choose nonnegative integers `(n_d,p_d,r_d)` summing to `m_d`. The tail counts at threshold `d` are determined, before updating the state, by

```
P_d = P+p_d+R-r_prev + 1[b_a>=d],
N_d = N+n_d.
```

All form `R` centers of degree at least `d+2` have level at least `d`, and the two excluded groups (degrees `d+1,d`) do not. Add `P_d(n-P_d)+N_d(n-N_d)` to the state's best accumulated objective `S`. Update the cumulative counts, set `r_prev=r_d`, and add `(d-1)n_d` to `L_+`. Retain the largest objective for duplicate resulting states. At the end keep only states with cumulative `P=h`. At threshold one, the positive tail consists of the root if positive, all form `P` centers, all form `R` centers except the last group of degree two, and `L_+` positive leaves. The negative tail consists of all form `N` centers and the other leaves (including the direct root leaves). Equivalently, if `L_tot=l+sum_d (d-1)m_d`, these tails are

```
P_1 = P+R-r_prev+L_+ + 1[b_a>=1],
N_1 = N+(L_tot-L_+).
```

Add the last threshold term. Maximize over states and `h`. Every counted option is an actual edge orientation, and every maximizing orientation has one of these forms as proved above, so this dynamic program gives the maximum `S` exactly. Equation (1) gives the arrangement value; retain maximizing transitions and use the sorting of levels in §2 to recover an arrangement (at a maximal `S` it necessarily attains the optimum). Each of the five counters is at most the order `n`. There are `O(n^5)` states, `O(n^2)` choices per state and at most `n` thresholds and `n` trials of `h`, giving for example `O(n^9)` elementary integer operations and polynomial space. This is only an explicit polynomial bound, not a tuned implementation or asserted optimal running time. All integers have polynomially bounded bit length. This proves the claimed sharp fixed-radius classification.

## 5. Reproduction and limitations

`verify.py` and its checked `evidence.json` separate literal small-tree brute-force orientation/numbering tests, the radius-two dynamic program, actual physical spoke/anchor normalizations, and exact multiplicity arithmetic on the large explicit reduction. Large theoretical multiplicities are evaluated by elementary counts, not by allocating all vertices in the fixture; the mathematical reduction itself explicitly expands those vertices. The tests do not replace the universal proof. No practical speed, deployment, or GPU/LLM measurement is claimed.
