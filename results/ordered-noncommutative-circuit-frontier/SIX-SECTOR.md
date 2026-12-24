# A six-sector exact crossing construction for every symmetric noncommutative degree

Conditional on the named recent crossing lemma and sharp universal trilinear-format theorem, every equality-only ordered pattern with p pair labels, each appearing twice, has an exact division-free circuit of exponent

    3p/(2 sqrt(5)) + O(1).

Precisely, if p is divisible by six, the exponent is at most 3p/(2 sqrt(5)); otherwise pad p to the next multiple of six, adding at most five dummy pair labels. This applies to every chord arrangement, not just the fully crossing or symmetric placement. For a general fixed-degree d symmetric noncommutative polynomial, reduce to equality-only patterns, enumerate k labels of multiplicity at least three, and process the remaining p pair labels. Since 3k+2p<=d,

    exponent <= d · 3/(4 sqrt(5)) + O(1).

An arbitrary positive exponent slack is understood throughout; the O(1) is bounded independently of d. The field and d are fixed as the alphabet size N grows. This improves a direct four-quarter two-cut compiler with bound d/(2 sqrt(2))+O(1). The strongest low-degree bounds remain sqrt(2) for d<=5 and 51/25 for d=6 (the accompanying ordered reader construction). The new geometric content is an exact simultaneous three-cut bridge budget of 2p/3 on any perfect matching, proved below. We do not claim the sharp high-degree coefficient or an improvement to ordinary matrix multiplication's exponent.

## 1. Six equal physical sectors and three half cuts

Take p divisible by six and write m=p/3. Split its 2p consecutive positions into six sectors of m positions. Every pair label is an equality wire between its two occurrences. Use the three cuts with first sides the sectors {0,1,2}, {1,2,3}, {2,3,4}, respectively (indices modulo six). Their membership bit vectors at sectors 0,...,5 are

    100, 110, 111, 011, 001, 000.

Group opposite sectors into pairs (0,3),(1,4),(2,5). Call the three groups 0,1,2. Associate the three cut coordinates to groups 1,2,0 respectively. Then an opposite-sector edge crosses all three cuts. An edge at circular distance two crosses the cuts associated with its two endpoint groups. An adjacent-sector edge crosses just the cut associated with the UNUSED group. A within-sector edge crosses none. This follows directly by XOR of the displayed vectors.

Let t_i count opposite edges in group i, so 0<=t_i<=m, and P=sum_i t_i. Let A_i count adjacent edges between the other two groups, A=sum_i A_i. Let I_i count within-sector edges in group i. The other edges are exactly the distance-two edges. The degree total at the two sectors in group i is 2m. Those degrees count 2t_i, 2I_i, the distance-two edges incident to group i, and the adjacent edges A_j+A_k with j,k different from i. Thus the number d_i of crossings of the NONopposite edges at cut i (under the associated group indexing) satisfies

    d_i = 2m - 2t_i - 2I_i - (A_j+A_k) + A_i
        = 2m - 2t_i - 2I_i - A + 2A_i.

The budget left for compressing all opposite edges if the total desired bridge exponent is 2m is therefore

    b_i = 2m-d_i = 2t_i + 2I_i + A - 2A_i.                (1)

If any b_i>=P, the direct unexpanded cut already has bridge exponent at most 2m. Otherwise a simultaneous multicut construction may be needed. No assumption about balance of t_i is made.

## 2. Three-cut unequal-weight Walsh upper from the two-cut lemma

We use Zhu--Ren--Liu, [Sharp Two-Cut Trade-offs and Three-Cut Separations for Restricted Partition Rank](https://arxiv.org/html/2612.31998v1), Lemma 2.3. Over a large fixed base D, two independent equality labels with logarithmic widths x,y admit an exact sum of poly(log D) integral coefficient pieces. Every such piece has BOTH transverse pair factorizations; their logarithmic lengths r_0,r_1 satisfy r_0²+r_1²<=2(x²+y²)+o_D(1). Zero-width labels can instead be treated as dimension one, or padded at arbitrarily small exponent slack. This is the imported theorem; a sum of unrelated oriented pieces would not suffice.

For the three groups of opposite edges, combine each group's independent labels into one alphabet of width t_i. Orient their endpoints by the first chosen cut. Across the three cuts the relative sign columns are (+++), (++-), (+--), in some order. They are exactly three columns of the 4-column Walsh matrix on the three rows w=0,e_1,e_2. The fourth column is a dummy equality of dimension one. Include the missing fourth Walsh row w=e_1+e_2 as FORBIDDEN, not as an allowed cut.

For arbitrary resulting widths t'_i>=0 and budgets b'_i>=0 on a subset of the three allowed cuts, the following condition suffices for an exact decomposition with bridge rank exponent at most the respective budget (plus arbitrary slack):

    sum of selected b'_i² >= 4 sum_i (t'_i)².              (2)

To prove this claim at arbitrary alphabet size, take a large fixed base D and h independent digits, so that the alphabet size is D^h (pad with zeros for other sizes). Use the two-level synchronized pairing on the entire tensor product of h digits. Initially each of the h digits has the four base-D logarithmic widths t'_i, including the zero-width dummy, up to rounding. Pair labels whose F_2² column labels differ in the first bit, separately in each digit, and expand all their integral crossing polynomials. For every choice of coefficient pieces across ALL h digits, choose ONE common transverse orientation bit. No tensor product of independently oriented pieces is used.

For bit b let E_b be the mean over the h digits of the sum of squared base-D logarithmic widths of all resulting banks. In particular these are mean SQUARES, not squares of mean widths. If the preceding energy is E, the per-digit simultaneous bounds give E_0+E_1<=2E+o_D(1), with a uniform error on bounded widths. One common bit fixes the same relative parity of all original hubs in every digit for every surviving Walsh character. Pair the two remaining banks separately in each digit at the second level and expand again. Select the second bit by the same mean-square rule on the entire expanded word. The first-level factors remain local on the selected shores because endpoints grouped in one intermediate bank have identical memberships up to fixed relative signs for all surviving rows.

Give the forbidden row and every unselected row budget zero; add small positive slack to selected budgets. At a stage with s surviving characters keep E strictly below the average of their squared budgets. The child energy sum and the two child budget averages imply at least one child inherits strict slack (use a fixed error margin at the two stages). Never enter an all-unselected coset. At the final row, the logarithmic width of the product bridge, normalized by log(D^h), is the mean of the per-digit widths, at most sqrt(E) by Cauchy--Schwarz. This is within the chosen budget plus slack. The exact coefficient expansion, with one permissible orientation chosen per entire piece word, therefore yields the original equality tensor as a sum of factorizations across selected cuts. Round the intermediate base-D logarithmic dimensions upward on a fixed fine mesh, retaining zero restrictions for dummy or padded coordinates; the finite meshes and positive budget slack preserve all inequalities. Each digit now has a finite collection of possible coefficient pieces and reader maps. The number of histories is poly(log D)^{O(h)} (two fixed levels and finitely many rounded types), adding arbitrarily small exponent overhead as D increases. The result is a common-cut fixed-type tensor product, suitable for the reader compiler below, not an assertion about a universal finite-size rank bound. This proves (2) as an exponent upper with exact field evaluation. We do not assert that this sufficient condition is sharp for unequal widths or these three cuts.

Nonopposite edges and any untouched direct opposite wires keep their own labels. Once an orientation is chosen, their internal edges are wholly local to that side. Their crossed edges simply multiply the bridge size by the corresponding independent dimension. They are not expanded in the Walsh process.

## 3. Every matching has a bridge budget of 2m

We prove that either one direct cut works, or (2) applies after leaving some opposite wires uncompressed. In (1), internal edges only increase the budgets. If every A_i<=A/2, then b_i>=2t_i, all nonnegative, so (2) holds with no direct reserve.

Otherwise exactly one A_i>A/2. Relabel it as i=1. Put a=A_1-A_2-A_3>0, and let δ=t_1-t_2-t_3. Dropping the nonnegative bonuses, the budget vector dominates

    b = (2t_1-a, 2t_2+a, 2t_3+a).                          (3)

If a<=δ, its first coordinate is >=P and a direct cut suffices.

Suppose a>δ. If a>=2t_1 then the first coordinate might be negative, but the other two give

    (2t_2+a)²+(2t_3+a)² - 4 sum t_i²
        = 4a(t_2+t_3)+2a²-4t_1² >=0.

Use only the nonnegative budget coordinates. If a<2t_1, all coordinates of (3) are nonnegative. Their squared norm minus 4 sum t_i² is

    a(3a-4δ).                                               (4)

So δ<=0 or a>=4δ/3 again suffices by (2).

The only remaining interval is δ>0 and δ<a<4δ/3. Leave q=2δ-a of the t_1 opposite wires UNCOMPRESSED, so 0<q<δ<=t_1. These are integer counts: all t_i and A_i are literal integers. Each such wire crosses every cut, subtracting q from every budget and from the first group width. The new lower-bound budget vector from (3) is

    (2t_1-a-q, 2t_2+a-q, 2t_3+a-q),

which is componentwise nonnegative (first equals 2(t_2+t_3), the others are 2t_i+2(a-δ)). Its squared norm minus 4[(t_1-q)²+t_2²+t_3²] is exactly

    a(3a-4δ) + q(4δ-2a) - q² = 4(a-δ)² >=0.

Apply (2) to these remaining three groups and budgets. The reserved q wires and all other direct crossings fit the overall 2m budget. Negative budget coordinates in the earlier case are forbidden row choices, not negative ranks. If all t_i=0 the direct count test suffices, since sum b_i>=0. This exhausts every nonnegative integer ledger in (1). The new part is the partial direct reserve q, which removes the intermediate imbalance interval missed by applying the three-cut sphere alone.

## 4. Correctly ordered circuit compiler

The three physical cuts are cyclic half intervals of p positions on each side. Each coefficient history chooses one of them with bridge log width <=2m=2p/3. For each cut cyclically shift the whole input word to its first boundary, then divide each half into two consecutive groups of p/2 positions. Materialize all ordered monomials in those four groups; their cost is O_d(N^(p/2)). Treat them as four superletters, each alphabet of size N^(p/2). Each side of the chosen cut now has an arbitrary fixed trilinear coefficient reader on its two superletters and the bridge. Import Alman--Conner--Michalek--Vassilevska Williams, [The sharp universal exponent for asymptotic tensor rank](https://hexagonmath.org/2612.05793v1), Dec22 Theorem 1.2: if log dimensions form a triangle, the sharp universal asymptotic rank exponent is its smallest-enclosing-disk diameter. The reader logs (p/2,p/2,2p/3) form an acute isosceles triangle. Its diameter is

    2 (p/2)² / sqrt(p²-(2p/3)²) = 3p/(2 sqrt(5)).

We use the theorem for fixed tensors, not as a uniform finite-size rank bound. Fix the large crossing base, so the set of coefficient pieces is finite. For words of pieces in the h-fold tensor power, type-round the frequencies upwards on a fine mesh 1/L to one of finitely many fixed blocks, then tensorize its sufficiently large fixed exact rank seed. Remove extra nonzero factors by restricting at any nonzero pure coordinate triple, rescaling a field scalar; padding zeros are used only to adjust declared mode sizes, not as those triples. The log errors tend to zero with mesh and base slack. Decomposition linear maps are Kronecker products of fixed coefficient matrices. They are implemented by modewise multiplication by each fixed matrix, O(h) passes over a grid no larger than the maximum of the rank, input and output dimensions to the h power. Thus BOTH full reader arrays can be computed at the asserted exponent with any positive slack, and the transposed scalar decoder has the same cost. Dot their bridge coordinates (ordered multiplication of adjacent halves) and sum over piece words. The poly(log D)^h multiplicity adds only an arbitrarily small exponent. Zero padding transfers from D-powers to arbitrary alphabet N.

To restore the original cyclic positional order, use the fixed-degree interval-type circuit conversion (Raz, [Exponential Lower Bounds for Non-Commutative Circuits](https://arxiv.org/html/2612.06725v1), Lemmas 3.1--3.2). For an ordered polynomial linear in its first positional group, reverse suffix contexts from root to first-position inputs: at each ordered product propagate right factor times current context to the left child containing position one, with scalar empty intervals handled centrally. Sum contexts along fanout. This computes all left quotients Q_i in O_d(circuit size). If the output was sum a_i Q_i, return sum Q_i a_i to shift that group to the end. Repeat a fixed number of times to undo the rotation of the whole polynomial. This never commutes individual factors. The exact ordered four-letter wrapping equivalent uses the transposed outer decoder H^T on the inner reader values, as in the accompanying sharp quartic compiler. All evaluated operations are binary sums or ordered products over the field's free associative algebra. Scalar coefficients are central.

For p not divisible by six, append at most five dummy pair labels on extra positions, with both readers the unit at index one and zero elsewhere. Their introduction leaves the polynomial unchanged. Equality-only indicators span symmetric noncommutative polynomials of fixed degree via integer Mobius inversion on equality partitions, valid in every characteristic. Each singleton label is summed once; repeated labels of multiplicity>=3 can be enumerated as before, absorbing fixed letters into positional neighbors without commuting. For fixed d, preprocessing O_d(N) per enumeration is dominated by the bound, and if no pairs remain direct enumeration suffices. This proves the claimed all-degree exponent. The sharper finite-degree quartic/quintic and degree-six results can be retained as separate theorems.

## 5. Prior gate, assumptions and exact controls

The prior equal-scope [Khoruzhii Nov27 kernel-checked crossing decomposition](https://lemmata.iol.berlin/crossing-decomposition) gives 5/3 for degree <=5 and identifies ABCABC as an explicit further problem. [Hrubes 2026](https://doi.org/10.1137/24M1666884) earlier gave 1.96 in odd characteristic. [Sra Nov25](https://hexagonmath.org/pdf/2611.01066v1) proves the unrestricted transversal partial-transpose exponent from the Euclidean-price and crossing results, not a circuit on prescribed consecutive intervals. Raz's Dec4 lower gives a linear-in-degree exponent obstruction (circle-placement constant sqrt(3)/(2π) in the fully repeated family). No equal-scope stronger all-degree circuit upper surfaced in fresh Dec24 arXiv/GitHub/2025--26 searches. The sharp trilinear-format and integral two-cut statements are explicitly imported recent unrefereed theorems. The degree ledger, synchronization, partial direct reserve and ordered compilation here are the new arguments; no independent proof of those imported papers is claimed.

The verifier uses exact rational/integer arithmetic on all 12-position matchings, arbitrary aggregate ledgers, all actual sector-side bit classifications, and literal signed two-level unequal Walsh coefficient pieces with dimension-one dummy. The multi-digit orientation rule is proved by the per-digit squared inequalities and averaging; the finite fixtures check the local factor identities and budget arithmetic, not asymptotic rank. The accompanying sharp reader verifier covers transposed decoder and cyclic ordered contraction. No tests extrapolate an asymptotic theorem or measure hardware.
