# The O(log w) pairwise rounding bound is sharp even for positive iid one-binade data

There is a positive, single-binade, exactly stored iid input family on which ordinary balanced nearest averaging has signed bias and RMS error **Ω(p) ulps**, at an explicit finite width w with p=Θ(log w). Every node has two comparable positive operands, and the ideal floating-point products can be realized by multiplying each input by 1. In fact **one and the same input law** falsifies both fixed tie parities: with probability ≥7/8−o(1), the pairwise ties-even and pairwise ties-odd outputs on the same leaves are *both* Ω(log w) ulps from the correctly rounded sample average. Thus choosing one global parity even adaptively for the whole dot cannot fix this family. The construction also gives Ω(p) bias in the fixed-p width→∞ limit. This strengthens ebebb264… from Ω(log p): the scales now grow by a fixed multiplicative ratio, not a power of the preceding scale.

The deterministic elementary upper bound is (log₂ w)/2 ulps on this averaged uniform-grid tree. We match its order under iid data (not its coefficient), with an explicit but deliberately conservative constant, not a benchmark at practical p. This is a lower bound for the specified nearest pairwise tree and the two global tie parities, not for all summation or matrix multiplication algorithms.

## 1. A better local defect bound

Use the integer grid, translate a preferred reference to 0, and let T(x,y) be nearest-even of (x+y)/2 on signed integers. If exactly one argument changes by Δ≥0 and the other is held fixed, the output change lies in [0,Δ/2+1]: monotonicity gives the lower bound and two rounding residuals of magnitude ≤1/2 give the upper. Along a B-leaf balanced subtree, changing one leaf by Δ therefore affects the root by at most Δ/B+2. Change l leaves successively to get l times this bound, even if other defects already exist. In particular for **a block with an unknown large background**, its rounded output differs from the hypothetical baseline block output by at most (D/B+2)l when l of its original inputs in [0,D₀] are replaced by D. This is the key improvement over bounding background outputs by D₀ and all their path roundoff by O(log B).

The integer even-reference trap from ebebb264… holds also on signed data by reflection and the same one-off contraction: g(z)=T(z,0) has |g(z)|≤2|z|/3, and either sign of an isolated defect with |z|<S/2 is erased by log₂ S such halving rounds (S dyadic). If the root second moment about its preferred reference is ≤1/16, one additional level contracts it by at most 23/24. Also in an S-input upper tree whose actual nonzero input count is at most J, the final rounding error relative to its exact mean is bounded by J in grid ulps, by the deterministic geometric level ledger.

## 2. A constant-ratio bridge

Suppose an iid law on integer coordinates [0,D₀], D₀ dyadic, has a preferred-reference trap at width 4D₀: the pairwise output's second moment about q is ≤1/16, where q is fixed preferred for the chosen tie parity. Work relative to q. Put

    B=4D₀·2^256,   S=32,   N=S B=4D,   D=2^261 D₀,   η=1/(32D).

Independently replace each leaf by D with probability η. Sample the full baseline arrays first, then flags, so baseline B-block roots Z_i and all replacement flags are independent. Z_i here denotes the hypothetical old rounded root **minus q**. By the integer trap, m=E Z_i²≤2^(-19), since (23/24)^17<1/2. Let K count nonzero Z_i and let L count replacement flags. Then J=K+L counts independent Bernoulli summands, with

    E J ≤ 32m + 1/8 ≤ 1/8 + 2^(-14).
 
A replacement-containing block has new relative counter differing from Z_i by at most (D/B+2) times its number of flags. By the deterministic upper-tree nonzero count ledger and the bound of J on its number of nonzero actual inputs, the final relative magnitude obeys
 
    |X| ≤ Z̄_abs + α J,
    Z̄_abs := (1/S) Σ |Z_i|,     α=1+D/N+2/S=21/16.

If J=0 then X=0. If J=1 is one flag with K=0, the single defect's relative block counter has magnitude at most D/B+2=10<S/2, so X=0. If J=1 is one nonzero baseline block z and L=0, it disappears when |z|<S/2; otherwise |g^5(z)|≤|z|/S+1≤3|z|/S because |z|≥S/2. Summing that last case over the S possible outsider blocks costs at most 9m/S in second moment. For J≥2 use (u+v)^2≤9u²+(9/8)v² with u=Z̄_abs, v=α J, plus Jensen and independent Bernoulli second factorial moment. This yields

    E X² ≤ (9+9/S)m + (9/4)α²(E J)²
         ≤ 16668319617 / 274877906944 < 1/16.

So the modified distribution is trapped about the **same q** already at width N=4D. The argument used the same add-flag operation regardless of the parity and did not need the two coupled trees to make the same local choices. Signed relative coordinates are allowed and the comparison is carried out in the original [0,D] grid.

## 3. Linear-in-precision amplification and simultaneous failure

Start at D₀=16 with equal mass on the two adjacent integers 0 and 1. At width 4D₀, ties-even is trapped about 0 and ties-odd about 1: the nonpreferred probability squares at every level and each deviation magnitude is one. Perform j consecutive bridges of §2 on this **same** initial law, with D_j=16·2^(261j). The bridges preserve both traps for the two fixed policies; the exact population mean μ_j rises by at least 1/64 per stage, since (1−η)μ+ηD≥μ+1/64 for μ≤D_previous≤D/2. After j steps μ_j≥j/64. At width w=4D_j each individual algorithm has M₂≤1/16 around its respective q=0 or1, so its expected relative counter magnitude is ≤1/4. The correctly rounded target is within 1/2 of the exact sample average in grid units. Since the sample average Y has Var(Y)≤D_j μ_j/(4D_j)=μ_j/4, P(Y<μ_j/2)≤1/μ_j. Union bound over both trees on the same leaves gives probability ≥7/8−1/μ_j that **both** outputs equal their low reference 0 or1 and are at least μ_j/2−3/2 ulps wrong relative to correctly rounded Y. Their own expected error in absolute magnitude (and RMS) is ≥μ_j−5/4 ulps relative to the exact sample average. After this width the stable traps give convergence to 0 and 1 respectively as dyadic width tends to infinity at the same chosen p.

For p≥log₂ D_j+3=261j+7 choose H=2^(p−1), K₀=5H/4 even, and embed each integer leaf X as (K₀+X)/H. This remains inside one positive binade because H≥4D_j, and translation by K₀ preserves the physical tie parity. Each node can be implemented as RN_p(a+b) followed by exact halving, with the sum in [2,4) and the average in [1,2), all normal values. At p_j=261j+7, w=4D_j, we have p_j=log₂ w+1; more generally choose largest j with p_j≤p. Then the bias and errors just bounded are Ω(p)=Ω(log w) in physical ulps. A positive stored dot can realize these leaves with deterministic right factor 1, so there is no product rounding to exploit, and a dense product with all-ones right factor includes those same scalar failures. This does not claim both factors have independent nondegenerate identical laws.

## 4. Replay and prior scope

Run python3 verify_pairwise_rne_iid_linear_precision_bias.py. The replay verifies exact constants and trap initialization, finds the need for the +2 defect-influence correction in literal finite examples, tests paired full-tree comparisons over signed and nonsymmetric baselines, and checks both globally opposite tie modes in smaller exact-precision toy laws. The actual asymptotic construction has symbolic dyadic sizes; the finite replay does not enumerate its enormous values.

This extends the one-binade separation and prior comparison in ebebb264…. [Hallman–Ipsen](https://arxiv.org/abs/2203.15928) give computational-tree summation error bounds, and [Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) study classic sequential stagnation and probabilistic rounding. The matched-order lower here is specifically for iid data and nearest-only **ordinary balanced trees**, with two neighborhood parity modes simultaneously falsified, not merely a deterministic prescribed bad rounding sequence or same-sign errors posited independently.
