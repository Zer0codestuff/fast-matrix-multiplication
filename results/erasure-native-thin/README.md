# Exact leading-one thin multiplication via erasure-support partitions

For every fixed real `0 ≤ a < log2(4/3)/4`, a product of an `N by k` and a `k by N` matrix, `1 ≤ k ≤ N^a`, has an explicit integer split bilinear formula of length

    N² + O_a(N^(2 − (log2(4/3) − 4a)/3)).

All three coefficient banks are ternary, and the ordered identity holds over every associative unital ring. In particular,

    k ≤ N^(1/10)  ==>  N² + O(N^(2 − 1/200)) products.

The leading coefficient is one, not merely a width-dependent constant. The full output flattening gives the matching leading lower bound over each field and Z. This statement counts products, not additions or wall time, and is not an improvement to the unrestricted square exponent.

**Prior-art clarification (December 21, 2026).** In [*Thin Matrix Multiplication in O(N²) Time*](https://github.com/izulin/thinmatmul/blob/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex#L133-L139), dated December 16, 2026, Przemysław Uznański gives exact leading-one scalar-product counts through every fixed width exponent below 1/2 and O(N²) total work. [The universal-circuit theorem](https://github.com/izulin/thinmatmul/blob/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex#L587-L608) gives the ordered integral result even for arbitrary biadditive pairings. Its width and work guarantees are stronger than the ones proved here. The contributed material here is the explicit ternary tape and the actual-erasure matching construction, including its separately stated bipartite two-cover. We claim no leading-one width, count, or runtime priority, and no optimality or priority for the coefficient alphabet or graph covering.

## 1. A different dense induced-matching partition

Put `M=2^D`. Use the binary words of length D as row and column labels. Let C be a binary linear subspace of dimension h. A pair (x,y) is a good cell exactly when its set E of agreement coordinates does not contain the support of any nonzero codeword of C. Thus missing cells depend on support containment, not just on the size of E.

Fix E and the common bits there. On its complement all row/column bit pairs are 01 or 10. Parameterize an ordered edge by the string of row bits outside E. Partition those strings into the cosets of C punctured at the **actual** agreement set E. All strings in this class have the same E, so the whole class is good or the whole class is missing. On a good class the puncturing is injective, by the definition of good. Consequently each coset is a matching of exactly 2^h edges. If two orientations differ by the puncture of a nonzero c in C, their crossed row and column agree at every coordinate of the support of c: on E by the fixed common labels, and on the complement because the two row bits differ precisely at the nonzero bits of the punctured c. Hence both crossed pairs are globally missing. These cosets partition all the good cells into disjoint induced matchings in the bipartite graph. We do not need an undirected quotient or the all-ones word in C.

For independent uniform x,y the chance of agreement on a fixed w-element support is 2^(-w). Thus the missing fraction is at most

    W(C)=sum_(0 != c in C) 2^(-wt(c)).

Choose a generator matrix with h rows by columns. For a random such matrix G (independent uniform binary columns) and any fixed nonzero message u, its image uG is uniform; the expected weight factor is (3/4)^D. In particular, the initial expectation of the message sum is `(2^h−1)(3/4)^D`. With t columns already chosen, the conditional expectation is

    (3/4)^(D−t) sum_(u != 0) 2^(−wt(uG_prefix)).

Enumerate all 2^h candidates for each next column and pick a minimizer of the displayed conditional expectation with that column fixed. This is a deterministic finite construction using only comparisons of integers after clearing the common powers of two. Its objective never exceeds the initial bound. If the initial bound is <1, a nonzero message cannot encode to zero (its single summand would be 1), so the resulting C has dimension h. Producing the generator this way costs O(D 2^(2h)) operations on O(D+h)-bit integers with parity computations, polynomial in M.

For arbitrary N choose D so that N≤M<2N and restrict the two label banks to N words each. Inducedness is preserved; the number of missing cells S and the number J of nonempty matchings satisfy, with `v=log2(4/3)`,

    S ≤ M² 2^(h−vD),       J ≤ M² 2^(−h).

We do not divide an outer-size constant into the rank claim: the graph is cropped **before** any bilinear tape is emitted, and the leading term is the number of actual cells, N².

## 2. Rank conversion and parameters

Apply the [integer affine-key compiler](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/966c219d1c7a7c06b6f338e6d1f578b729f8b1e6/results/native-thin-leading-one/README.md) to this graph. It spends k² products on each missing cell, one private product on each good cell, and O(k sqrt(m)+k²) shared products on each induced matching of m cells. Summing gives

    R ≤ N²+(k²−1)S+O(k N sqrt(J)+k²J).

Only the graph family changes. For clarity: the compiler assigns seats distinct points in a prime affine plane of order O(k+sqrt(m)). Each non-first channel has a different slope. The sum-product on each slope class is shared. At output seat j the private product subtracts from its first left factor, and adds to its first right factor, the cells agreeing with j in their unique slope. This cancels all other diagonal monomials. Distinct-seat crosses are missing cells, and a monomial common to both a shared and the private expansion has opposite signs. The literal ordered coefficient certificate below reconstructs these gates independently of the proof.

Choose the largest nonnegative integer h with `2^(3h) k² 3^(2D) ≤ 4^(2D)`. Equivalently `h=floor(2(vD−log2 k)/3)`. For the claimed range, h is nonnegative and h<vD. The two largest excess ratios are both `O(k^(4/3) N^(−v/3))`: substitute h into `k² 2^(h−vD)` and `k 2^(−h/2)`, respectively. The last term is the square of the latter ratio, and is no larger in the claimed range. This also gives a single integer-comparison parameter rule that takes only N and k, not a real exponent a. For the simple named case choose `h=floor(21D/100)`. The exact inequality `3^200 < 2^317` shows `v>83/200`, giving the claimed 1/200 saving. Finite small N can always use classical multiplication.

There is a separate width-two refinement. On each matching use just one shared product in the second channel and one private product per seat, with the second channel included at every other seat. On a missing cell let the left variables be x,y and right variables u,v. The only surviving cross corrections for the two possible endpoint cases are `P=(x+y)v` and `Q=y(v−u)`. They are subtracted where needed. `W=(x+y)u` and Q supply the actual missing output `W+Q=xu+yv`. The exact same bank is used in all matches. Thus `R ≤ N²+2S+J`; setting `h=floor(vD/2)` gives `N²+O(N^(2−v/2))` at width two. This refinement uses the signed endpoint ledger of the subset-coded width-two construction.

## 3. Two induced-matching families cover the full rectangle

A separate graph consequence improves the explicit two-cover exponent for a complete **bipartite** graph. For all N its edges are the disjoint union of two graphs, each of which partitions into `O(N^(2−v/2))` induced matchings, where `v/2=1−(log2 3)/2=0.207518...`. The first graph can contain all but `O(N^(2−v/2))` cells. The two pieces are not claimed to be induced in their union.

Choose C to be intersecting: any two nonzero supports have a common coordinate. Apply §1, and form a second copy of the same graph by complementing all column labels. Every cell belongs to at least one graph. Otherwise its agreement set and its disjoint disagreement set would each contain the support of a nonzero codeword. Assign shared edges to the first graph and remove them from the second. Deleting edges from a graph and from its constituent induced matchings preserves inducedness. The same crop to arbitrary N can be made in the union after reflection.

Here the needed code has `h=floor(vD/2)−1` for sufficiently large D. A random generator maps any two distinct nonzero messages to independent uniform words. Their supports are disjoint with probability `(3/4)^D`. Let B count unordered distinct nonzero message pairs that have disjoint supports, and let W denote the weighted message sum from §1 (prior to checking injectivity). Thus `E B=binom(2^h−1,2)(3/4)^D≤1/8` and `mu=E W=(2^h−1)(3/4)^D`. Use the potential `B+W/(4 mu)` and deterministic conditional expectation by columns. Pair indicators whose prefix already intersects are zero; other pair probabilities are `(3/4)^(D−t)`. The weighted sum has the earlier conditional expectation. The final potential is at most 3/8, hence B=0 and W≤(3/2)mu. For sufficiently large D this last bound is less than one, proving injectivity. Thus the code is intersecting and has the required missing fraction. The search uses O(D 2^(3h)) integer comparisons and arithmetic with polynomial bit lengths. The graph consequences follow from the two bounds in §1. One can choose h with integers by testing `2^(2(h+1))3^D≤4^D`.

Intersecting binary linear codes and the rate used here are classical ([Cohen–Lempel](https://doi.org/10.1016/0012-365X(85)90190-6)). The new use is to complement the column bank in an actual-erasure partition so that the two hole sets are disjoint. For comparison, the explicit two-cover construction in [Alon–Moitra–Sudakov §2.2/§4.1](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf) gives exponent below 1.924 and also covers the undirected complete graph. Our exponent is about 1.792482 for the **bipartite** problem only. It does not assert optimality or global priority for all graph coverings. The two-cover is optional: §2 needs only the weight objective of §1, not intersection.

## 4. Scope and precedent

[Alon–Moitra–Sudakov, JEMS 2013, §2.2](https://people.math.ethz.ch/~sudakovb/induced-matchings.pdf) is the direct precedent for swap-orientation cosets as induced matchings. Their graph there uses a minimum Hamming distance threshold, and codes shortened by the number of equal coordinates. The ingredient used here is a different graph: an agreement set is forbidden if it contains an actual full codeword support, which allows puncturing at precisely that set and estimating the cost by a weight enumerator instead of a minimum-distance tail. Random linear-code erasure estimates and conditional expectation are standard. No priority claim about the full density/strong-coloring frontier is made.

The previous [native thin result](https://github.com/Zer0codestuff/fast-matrix-multiplication/commit/966c219d1c7a7c06b6f338e6d1f578b729f8b1e6) used the Hamming threshold graph and certified width `N^(1/34)`. [Brockett–Dobkin](https://epubs.siam.org/doi/10.1137/0205041) have leading coefficient one for logarithmic thin width with division by two; [Lee v2](https://arxiv.org/html/2612.07975v2) discusses the resulting subpolynomial-width bound and gives constant-factor rank at larger polynomial widths. [Tunc](https://hexagonmath.org/2612.03138v1) reaches constant-factor rank up to any fixed width exponent below 1/2, with an addition-cost bound. We claim the improved **leading coefficient one** range, integer ordered/ternary, not the widest quadratic-rank range or an addition-cost improvement.

## 5. Replay

    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json

The verifier checks the potential at every greedy commitment, identifies all full-host color classes by two equivalent predicates, verifies each crossed pair, tests crop stability and both colors of the complement two-cover, constructs general and width-two tapes, and independently expands every term's integer coefficient and noncommuting block outputs.
