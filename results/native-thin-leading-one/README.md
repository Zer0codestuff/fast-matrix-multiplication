# Leading constant one for polynomial-width matrix multiplication

For arbitrary N by k and k by N matrices, with 1 <= k <= floor(N^(1/34)), there is an explicit exact split bilinear tape with only ternary coefficients in all three banks and at most

    N² + O(N^(2−1/7480))

products. The same tape works over every associative unital ring, with ordered left-input then right-input products. Over a field or Z, N² is a lower bound by the full output marginal, so the leading coefficient is exactly one throughout a fixed positive polynomial width range.

This is a scalar-product count. We do not assert a leading coefficient for additions, a small square record, or an improved square exponent. Constructing the integer tape takes polynomial time in N. The proof combines the signed incidence construction from our subset-coded thin product, an affine-label scheme for general k, and the Hamming-distance induced matchings of Alon, Moitra and Sudakov.

**Prior-art clarification (December 21, 2026).** In [*Thin Matrix Multiplication in O(N²) Time*](https://github.com/izulin/thinmatmul/blob/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex#L133-L139), dated December 16, 2026, Przemysław Uznański gives exact leading-one scalar-product counts through every fixed width exponent below 1/2 and O(N²) total work. [The universal-circuit theorem](https://github.com/izulin/thinmatmul/blob/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex#L587-L608) gives the ordered integral result even for arbitrary biadditive pairings. Its width and work guarantees are stronger than the ones proved here. The contributed material here is the explicit ternary induced-matching compiler. We claim no leading-one width, count, or runtime priority, and no optimality or priority for the coefficient alphabet or graph covering.

## 1. Compiling any dense induced-matching partition

Let the row indices and column indices be the two banks of an N by N bipartite graph G. Let S be the number of missing cells. Partition its edges into J induced matchings. Induced means that the off-diagonal cells of the rectangle spanned by one matching are missing from the entire graph, not merely absent from that matching.

Compute all k² ordered coordinate products on each of those S missing cells. These supply the ordinary outputs there and an exact common correction bank. No other cells are in this bank.

For one matching, enumerate the m edges as (r_i,c_i), i in [m]. Let q be a prime at least max(k−1,ceil(sqrt m)), with q at most twice that maximum, or q=2 if it is smaller than 2. Index the matching seats by distinct pairs (u_i,v_i) in F_q². For g in {2,...,k} use the key

    key_g(i)=u_i+(g−2)v_i mod q.

Any two seats have at most one matching key: agreement at distinct slopes forces the two points to coincide. The prime field is used only to choose index classes in the compiler; input coefficients never enter that field.

For each g and nonempty key class I, compute the shared product

    D_(g,I) = (sum_(i in I) A[r_i,g]) (sum_(i in I) B[g,c_i]).

For output seat j, let g(i,j) be the unique matching key for i≠j when it exists. Compute one additional product

    G_j = (A[r_j,1]−sum_(i≠j with g(i,j)) A[r_i,g(i,j)])
          (B[1,c_j]+sum_(i≠j with g(i,j)) B[g(i,j),c_i]).

Add G_j and exactly one D_(g,I) per g>=2, using the key class that contains j. On the diagonal cell (r_j,c_j) this gives all k desired products. At any other diagonal (r_i,c_i), the D products contribute either nothing or exactly the one selected A[r_i,g] B[g,c_i]. That product is canceled by the negative A term and positive B term in G_j. Every surviving discrepancy has two distinct seats and therefore belongs to the common missing-cell bank. Subtract it using those already computed products. This is an ordered tensor identity, without division.

All three banks are ternary. The two inputs use distinct coordinates with coefficients ±1. A given monomial on an off-diagonal cell occurs at most once among the D products (the common channel fixes g), and at most once in G_j. If both occurrences are present, the A term in G_j cannot use channel 1 and therefore has negative sign. The discrepancy coefficient is consequently 0 or ±1. This also shows that sharing a correction product among outputs never forces a coefficient of larger magnitude in any one output.

A matching of size m needs m private products and at most (k−1)q shared products. If k=1 the formula is simply classical outer product. In general, using Cauchy–Schwarz on the matching sizes, the entire native rank is at most

    N² + (k²−1)S + O(k N sqrt(J)+k² J).                         (1)

The additional k²J term covers matchings smaller than k²; it cannot be dropped merely by assuming all matchings are large.

## 2. An explicit graph family with exact margins

Use the Hamming construction of [Alon, Moitra and Sudakov, Lemmas 2.9–2.19 and Theorem 2.20](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf). Here are parameters and proofs to make the present circuit self-contained. Let D be a multiple of 6, d=D/6 and M=60^D. The vertex set is [60]^D. Two vertices are adjacent if they agree in fewer than d positions.

The fraction of missing ordered pairs, including the diagonal, is

    60^(−D) sum_(i=d)^D binom(D,i) 59^(D−i)
      <= (59/54) (6^6·59^5 / (5^5·60^6))^(D/6).               (2)

Indeed successive summands have ratio at most 5/59. The entropy estimate for the first binomial follows without a numerical logarithm: multiply terms of (1+x)^D by 5^d at x=1/5 and retain its d-th term.

Use a binary linear code C of length D and distance at least d containing the all-ones word. Start with span{ones}; repeatedly add a word whose distance from the whole existing code is at least d, until maximal. Both resulting cosets retain the distance. Maximality means the radius-(d−1) balls cover the binary cube, hence

    |C| >= 2^D / sum_(i<d) binom(D,i)
         >= (2^6·5^5 / 6^6)^(D/6).                            (3)

The last sum is bounded by 5^d(1+1/5)^D. This greedy construction is polynomial in M by enumerating the entire binary cube and the finite code. It is a host-side edge coloring, not an additional arithmetic hypothesis on the input ring.

For each adjacent a,b, record the unordered pair of symbols in each coordinate. In the coordinates where a and b differ, record also the swap-bit string specifying the orientations. If r<d coordinates agree, use C punctured to D−r positions, e.g. by deleting the last r bits. Labels of the remaining positions use the same order for every pair in a fixed unordered-symbol class. Color the ordered edge by the unordered-symbol class and the coset of its swap-bit string modulo this punctured code.

A puncturing of fewer than d positions preserves dimension and has distance at least d−r. The class of ordered edges has |C| members. Two different ordered pairs in the same class differ by a nonzero punctured codeword. Their row vertices differ, and their column vertices differ. A crossed row/column pair now agrees on the r originally equal coordinates and the at least d−r swapped coordinates, so is absent. Thus the directed bipartite graph on left and right copies of [60]^D partitions into at most M²/|C| induced matchings. The two orientations of an unordered edge may belong to the same matching, since the corresponding crossed endpoints are absent diagonal cells. No extra graph edge is created by bipartizing.

To obtain any N, take the smallest multiple of 6 with 60^D>=N and restrict both vertex sets to the same N labels. This is a crop of a host of size at most a fixed constant times N. Inducedness is preserved by restriction and deletion of matched edges. The number of emitted cells remains exactly N², not the padded M². The missing count and matching count inherit the two upper bounds before the crop.

Let

    F = 6^6·59^5 / (5^5·60^6),
    H = 6^6 / (5^5·2^6).

Both satisfy F^220·60^78<1 and H^220·60^78<1 by exact integer comparison. Equations (2) and (3) imply

    S = O(N^(2−13/220)),    J = O(N^(2−13/220)).

Substitute k<=N^(1/34) into (1). The smallest saving exponent is 13/440−1/34=1/7480, from k N sqrt(J). This proves the claimed bound. All graph construction, prime selection, key labels and correction assembly can be done with explicit finite enumeration in polynomial time in N. Graph density is used for the count only, not for the coefficient correctness.

## 3. Comparisons and exact replay

[Brockett and Dobkin (1976)](https://epubs.siam.org/doi/10.1137/0205041) gave leading scalar coefficient one up to logarithmic width with multiplication and division by 2. [Lee, Optimal Bilinear Complexity for Thin Rectangular Matrix Multiplication](https://arxiv.org/abs/2612.07975v2), has a larger polynomial width range with a constant-factor N² rank bound over every field. [Tunc, Optimal bilinear rank and fast circuits for thin matrix products](https://hexagonmath.org/2612.03138v1), likewise gives a constant-factor rank bound in a larger range, and addresses total arithmetic cost. The comparison here is about coefficient one in a positive polynomial range, with native signed integer factors. It does not claim the thickest possible range or replace those arithmetic circuit results. The dense induced-matching graphs and their parameters are prior; the graph-to-ordered-bilinear compilation is the new step.

    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json

The verifier constructs the actual ternary tapes, independently expands their rank-one contributions, and checks every true output and zero coefficient by sparse integer arithmetic. It includes all 512 bipartite 3-by-3 masks, four nontrivial Hamming graph or cropped Hamming graph fixtures, ordered noncommuting block evaluations, and the two exact rational parameter inequalities. The small fixtures are checks of the compiler, not practical speed comparisons.
