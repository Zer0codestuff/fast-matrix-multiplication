# Optimal local realizers need linearly many orders even at ordinary dimension four

**Theorem.** For every integer N >= 2 there is an explicit 7N-element poset P_N of height at most three such that

    dim(P_N) = 4,     ldim(P_N) = 3,
    ceil(N/2) <= sigma(P_N) <= N+2,

where sigma(P) is the smallest number of partial linear extensions in a local realizer achieving frequency exactly ldim(P). In fact every local realizer of P_N of frequency at most three has at least N/2 orders.

This disproves Hodor–Sordyl's Conjecture 3 in its corrected existential formulation: optimal local-realizer size cannot be bounded by *any* function of ordinary order dimension. The counterexample does not count redundant orders and does not rely on the wording of an earlier version of the conjecture. The separation is between a bounded four full orders and a linearly growing number of orders when the optimal maximum occurrence is reduced from four to three.

## 1. Statement and priority

For a finite poset P, a partial linear extension (PLE) is a total order on an induced subposet. A local realizer is a collection of PLEs containing every comparable pair together in at least one order, and witnessing each orientation of every incomparable pair in some order. We include the trivial requirement that each vertex appears. The frequency is the largest number of orders containing a single vertex. Its least possible value is ldim(P). The dimension dim(P) is the least number of full linear extensions whose intersection is P (equivalently, a local realizer with full domain in every order). Define sigma(P) as the least size among local realizers of minimum frequency.

The precise target is Conjecture 3, §1.4 of Jędrzej Hodor and Jakub Sordyl, *Local dimension of a Boolean lattice*, https://arxiv.org/html/2512.10413v2 (revised 15 December 2025). The v2 statement explicitly asks for the existence, for every P, of an optimal-frequency local realizer of size at most f(dim(P)) for a single function f. Their Theorem 4 and Theorem 2 prove that a hypothetical f cannot be linear; they do not prove unbounded size at fixed dimension. The present result disproves the actual existence statement in v2, not the stronger universal phrasing in v1. The proof does not use either of those theorems.

Current primary comparisons, checked 31 December 2026: the December 18, 2026 computational note, https://isitsolved.com/journal/2612.01603/conjecture-3-local-dimension-of-a-boolean-lattice-exact, explicitly describes the conjecture as open and reports exact small-case data consistent with it; this is not a solution. The September 2026 paper *Relative dimension of posets*, https://arxiv.org/abs/2609.05166, studies a different parameter (an average occurrence rather than the size at optimal maximum frequency). The September 2026 work on minimum-dimensional realizers and bounded comparability degree, https://arxiv.org/abs/2609.17344, and the October 2026 work on forbidden standard examples, https://arxiv.org/abs/2610.24774, address ordinary dimension bounds rather than optimal local-realizer size. Targeted searches for Hodor–Sordyl Conjecture 3, fixed ordinary dimension with unbounded optimal local-realizer size, and relevant 2026 arXiv, GitHub, Hexagon, AI Proof Watch, Solved Conjectures, ProjectDiderot and the direct small-case note found no equal-scope proof. No priority claim beyond this checked literature is inferred from absence of a search hit.

## 2. The poset

For each index i in {1,...,N}, take seven distinct elements a_i, x_i, z_i, b_i, y_i, c_i, w_i. The strict comparisons are exactly the following.

- R comparisons: each of a_i and x_i is below each of b_j and y_j whenever i>j. At equal indices, the only R comparisons are a_i<y_i and x_i<b_i.
- S comparisons: each of a_i and z_i is below each of c_j and w_j whenever i<j. At equal indices, the only S comparisons are a_i<w_i and z_i<c_i.
- Every x_i is below every c_j and w_j; every z_i is below every b_j and y_j.
- x_i<a_j if i>j, and z_i<a_j if i<j.

No other distinct pairs are declared comparable. This is already transitive: the only possible two-step chains start at x_i or z_i and pass through an a_j to a maximal element. For x_i<a_j we have i>j, so every R comparison from a_j to a maximal element is also an R comparison from x_i; the S comparisons are included among the unconditional x-to-S comparisons. The z_i case is the reverse. All listed comparisons go from the x,z level to a or to the maximal b,y,c,w level, or from a to the maximal level. Consequently the relation is irreflexive, transitive, and has height at most three.

In particular each a_i is incomparable with each of b_i,c_i,x_i,z_i. Every x_i and z_i is below both b_i and c_i. For i<j, the comparisons a_i<c_j, a_j<b_i, z_i<a_j, and x_j<a_i all hold. These facts will be the entire lower-bound mechanism.

## 3. Two common orders, N small local orders, and four full orders

Here are two full linear extensions A and B. Concatenation means that every element of an earlier block precedes every element of a later block.

- A: first z_N,...,z_1; then for i=N,N-1,...,1 the four-element block (a_i,y_i,x_i,b_i); then c_N,w_N,...,c_1,w_1.
- B: first x_1,...,x_N; then for i=1,...,N the four-element block (a_i,w_i,z_i,c_i); then b_1,y_1,...,b_N,y_N.

Every comparison in §2 holds in both orders. In A, R comparisons between different indices follow the decreasing block order, and tie comparisons follow the displayed block. S maximal elements are last, z-elements are first; the extra x,z-to-a comparisons follow the prescribed block order or the first group. The corresponding verification in B is symmetric with R and S exchanged and ascending instead of descending indices.

We record explicitly the intersection of the two orders. Neither order reverses any poset comparison. Distinct elements of the same role x,z,a are ordered oppositely by the two orders, and all x-versus-z pairs are ordered oppositely (the first group in A consists of z, and in B of x). An x_i versus a_j is in the same orientation exactly when i>j, and a z_i versus a_j is in the same orientation exactly when i<j. Within each of the R-maximal bank {b,y} and S-maximal bank {c,w}, the order in A is the reverse of the order in B; the two banks are also ordered oppositely. For an R lower element a_i or x_i against an R maximal element, B always places the lower element first. A places it first exactly for i>j or at the appropriate equal-index positions: a_i before y_i and b_i, and x_i before b_i but after y_i. Thus the R intersection contains exactly the R comparisons and the extra pairs a_i<b_i. The symmetric S argument gives the S comparisons and the extra pairs a_i<c_i. The remaining cross-bank x-to-S and z-to-R comparisons hold in both by construction. This accounts for every distinct pair of elements. Therefore

    A ∩ B = P_N ∪ {a_i<b_i, a_i<c_i : 1<=i<=N}.

For each i, take the three-element PLE D_i=(b_i,c_i,a_i). Its domain is an antichain, so this is a valid PLE. The collection {A,B,D_1,...,D_N} covers all comparable pairs and both orientations of every incomparable pair: only the displayed two extra comparisons per index lacked their reverse in A,B, and D_i reverses both. An a,b,c element occurs three times, and x,z,y,w elements twice. Hence ldim(P_N)<=3 and the displayed realization has N+2 orders.

For ordinary dimension, take the full extension A' obtained from A by changing each R block to (x_i,b_i,a_i,y_i), leaving all other parts unchanged. The cross-index comparisons are unaffected, and each tie comparison x_i<b_i and a_i<y_i still holds; the changed order respects all x-to-a comparisons since those involve strictly different indices. Therefore A' is a linear extension reversing each a_i<b_i. Similarly B' is obtained from B by changing each S block to (z_i,c_i,a_i,w_i); it reverses each a_i<c_i and is a linear extension. A,B,A',B' realize P_N, so dim(P_N)<=4.

To show both lower bounds on dimension, take any i<j. The four lower elements (a_i,x_i,a_j,z_j) and four upper elements (b_i,y_i,c_j,w_j), in this order, induce the standard example S_4: each lower element is below all upper elements except its matched upper element; each of the two levels is an antichain. Indeed the within-index cross comparisons give the off-diagonal comparisons in the two pairs; the cross-index comparisons a_i to the S maxima at j and a_j to the R maxima at i follow i<j; x_i and z_j have their unconditional cross-bank comparisons. Neither possible x_i<a_j nor z_j<a_i holds (they would require the opposite index order). All other intra-level pairs are incomparable. The four matched pairs are incomparable as listed.

A full linear extension of S_4 can reverse at most one matched pair: reversing two would contradict the two opposite cross comparisons. Thus its ordinary dimension is at least four, and so is dim(P_N). Finally, a frequency-at-most-two local realizer of S_4 is impossible. The four mutually incomparable lower elements each have to share two distinct PLEs with every other lower element (one for each orientation), so their two-element membership sets are identical. The upper elements likewise share one common two-element membership set. Every matched lower/upper pair is incomparable, hence the two common membership sets coincide. The two PLEs therefore include the entire S_4 and fewer than four full orders cannot reverse all four matched pairs. Restricting a local realizer of P_N to this induced S_4 cannot increase its frequency. It follows that ldim(P_N)>=3. This proves dim(P_N)=4, ldim(P_N)=3, and sigma(P_N)<=N+2.

## 4. Every frequency-three realizer needs linearly many orders

Let L be any local realizer of P_N of maximum frequency at most three, and write K=|L|. For each i, choose an order p_i witnessing b_i<a_i and an order q_i witnessing c_i<a_i. These choices exist because both are incomparable pairs. Also choose u_i witnessing a_i<x_i and v_i witnessing a_i<z_i. All four selected orders contain a_i. Since x_i and z_i are below both b_i and c_i in P_N, neither u_i nor v_i can coincide with either p_i or q_i. For example, an order witnessing b_i<a_i and a_i<x_i would contradict x_i<b_i. The three other exclusions are identical using the corresponding poset comparison. We now partition the indices into two types, according to these arbitrary choices.

Type I: p_i=q_i. The labels p_i for indices of this type are distinct. If i<j of type I had the same label, then p_i=q_j would witness b_i<a_i together with c_j<a_j; the required poset comparisons a_i<c_j and a_j<b_i yield a strict cycle

    b_i < a_i < c_j < a_j < b_i

inside a single PLE, impossible. Therefore there are at most K indices of type I.

Type II: p_i != q_i. The two reversal labels p_i,q_i are distinct and appear at a_i. Both u_i and v_i are different from these two labels, and a_i appears in at most three orders. Therefore u_i=v_i, say h_i. For i<j of type II, equality h_i=h_j would witness a_i<z_i and a_j<x_j in the same PLE. The actual poset comparisons z_i<a_j and x_j<a_i then give the strict cycle

    a_i < z_i < a_j < x_j < a_i,

again impossible. Thus there are also at most K indices of type II.

Every index belongs to exactly one type, so N<=2K. This argument makes no assumption that A and B occur in the supplied local realizer, that it contains any full order at all, that reversal witnesses are unique, or that its PLEs have special domains. It applies to every realizer at the optimal frequency and even to indexed collections with repeated orders. Hence sigma(P_N)>=ceil(N/2), completing the proof.

For the proposed dimension-bound function f, all P_N have dim=4, and choosing N>2 f(4) excludes every local realizer of optimal frequency and size <=f(4). The conjecture is false. No analogous assertion for the exact leading coefficient of sigma, for arbitrary height-two posets, or for a practical comparison/ranking algorithm is claimed.

## 5. Exact controls

`verify.py` constructs the strict relation literally from §2 for all N=2,...,48, checks irreflexivity and actual transitivity, checks all ordered pairs against the literal full-order intersection in §3, and verifies the four full extensions and the displayed N+2 local extensions including each individual frequency. It checks every embedded S_4 at i<j. For every index it enumerates all orders of the three vertices in each same-index label exclusion, and for every i<j it enumerates all orders of the four vertices of each strict-cycle obstruction, allowing only partial extensions compatible with the induced poset. These finite exact controls are tests of the proof's structural claims, not a substitute for its all-N reasoning, and do not enumerate or optimize full poset realizers. `bash replay.sh` checks the frozen verification record byte-for-byte. The construction is purely mathematical; no practical runtime, storage or hardware performance is asserted.
