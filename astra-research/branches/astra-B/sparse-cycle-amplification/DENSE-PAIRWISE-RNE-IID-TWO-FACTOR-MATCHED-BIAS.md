# A matched-order dense pairwise-rounding lower bound with both factors iid

There are dense positive matrix products for which **all scalar entries of both factors are independent and identically distributed**, with exactly stored p-bit mantissas in one binade, yet the usual algorithm (individually rounded p-bit products, then a balanced nearest addition tree for each output) has Ω(log w)=Ω(p) ulps of systematic error. This happens at finite dyadic width w and p≈2 log₂ w. One and the same law breaks both global tie parities simultaneously. Moreover the leading dense error is asymptotically rank one, with operator norm asymptotic to nμ in root ulps (μ→∞ linearly in p up to a constant), not the square-root-n scale of an uncorrelated noise model. This strengthens 2cbf30a9… by removing its deterministic unit right factor. No fused MAC claim, no claim over all algorithms, and no implication for uniformly distributed mantissas or arbitrary tree shapes.

## 1. Stored-factor construction and exact multiplication routing

Use an auxiliary iid nonnegative integer law on [0,D/2]; draw it independently for every cell of both input matrices. Let X,Y denote a pair of those integer offsets. Embed them as 1+X/H and 1+Y/H, where H=2^(p−1)≥2D² and D is dyadic. These are positive p-bit mantissas within [1,2). Their exact product in H-units is

    H·(1+X/H)(1+Y/H) = H+X+Y+XY/H.

The product stays in [1,2) and 0≤XY/H≤1/8, so a separately rounded p-bit multiplication gives **exactly** the integer mantissa H+X+Y, without any tie. The true stored-operand product therefore differs from that mantissa in H-units only by its positive cross correction ≤1/8. Normalize each size-m subtree to an average by dividing by its dyadic size. Its physical stored values lie in [1,2), so ordinary addition followed by exact halving is exactly nearest averaging on the H-integer coordinate; translation by the even H preserves both tie modes. Consequently the trees act on the plain integer leaf law of X+Y, with common coordinate expectation μ=2 E X. This routing would not apply to a fused multiply-add that uses the small cross correction before its addition rounding.

## 2. Simultaneous fixed traps and their independent-factor bridge

Start with D₀=16 and let the single-factor offset be Bernoulli(1/4) on {0,1}. Then X+Y has masses (9,6,1)/16 on {0,1,2}. With ties-even its two extreme masses u,z and middle v evolve by (u²+2uv, v²+2uz, z²+2vz); after six steps the second moment about q=0 is <1/16 (exact replay). With ties-odd the two nonpreferred extreme masses square every step and the second moment about q=1 is likewise <1/16. These are traps at the initial width 4D₀ for the two global modes.

At each bridge put D=2^261 D₀, B=4D₀ 2^256, S=32 and N=SB=4D, just as 2cbf30a9… §2. **Independently for each operand**, replace its offset by D/2 with probability η=1/(64D). This turns the same initial one-factor law into another one-factor law; no correlated edits or pairing constraint on final operands. For a fixed output there are 2N independent replacement flags, and L has expectation 2Nη=1/8. The baseline block zero-count deficiency K is independent of all flags; since the same signed integer-grid trap gives baseline M₂ after the B-width ≤m=2^(−19), E K≤32m. Relative to the hypothetical baseline block, changing one X or Y flag changes the corresponding exact routed leaf count X+Y by at most D/2. The per-leaf tree influence lemma gives difference at the block root ≤D/(2B)+2, even if both flags occur at the same leaf (apply changes successively to that same counter). Thus the relative magnitude of the final rounded output satisfies
 
    |Z| ≤ avg |Z_i^base| + (1+D/(2N)+2/S)(L+K),

with coefficient 19/16<21/16 from the original bridge. For one replacement and no baseline defect the sole exceptional block magnitude is ≤D/(2B)+2=6<S/2, so the exact repeated-halving erasure remains valid. For the sole baseline outsider and for multiple defects all uses of J=L+K and Jensen/factorial moment are unchanged. Hence the exact second moment certificate in 2cbf30a9… §2 applies with slack, conserving both q=0 and q=1 traps at width N. This only uses independence of the lanes of one dot, not independence of different matrix outputs.

The leaf-count expectation μ'=2 E X'=(1−η)μ+ηD≥μ+1/128 since μ≤D₀≤D/2. Iterate j bridges with D_j=16·2^(261j); then μ_j≥j/128. Set w=4D_j and choose H=2D_j² (or any larger dyadic), so p=2 log₂ D_j+2 for equality and p=Θ(log w). For any larger requested fixed p take largest j with 2 log₂ D_j+2≤p. This gives μ_j=Ω(p) while both actual rounded trees have their computed relative counter's second moment within 1/16 of their q on the same samples. The deterministic one-binade average error bound is (log₂ w)/2 ulps relative to the exactly routed stored products, plus at most 1/8 regarding the true stored-operand products. Thus the usual worst-case depth order is again matched, now by independent nondegenerate draws for **both** operands.

## 3. Dense bias becomes the operator-norm leading term

Fix j and any square output side n (the result needs no constraint coupling n with w). Each exact routed sample average \bar M has expectation μ_j and variance ≤D_j μ_j/w=μ_j/4, by the upper support bound on X+Y and independence across a scalar output's lanes. The true stored-product sample average differs from H+\bar M by at most 1/8 H-unit. The stored average at the output is H+Z, with E(Z−q)²≤1/16 for q=0 or1. In these average-grid ulps, put E=rounded−true for each output. Then

    E[(E_ij+μ_j)^2] ≤ C(μ_j+1),

uniformly over outputs and both choices of one global tie parity. Hence with J_n the all-ones matrix,

    E ||E+μ_j J_n||_F² / (n² μ_j²) ≤ C(μ_j+1)/μ_j² → 0.

Even where outputs share A rows and B columns we only used the second moment of each single output; no decorrelation among entries is inferred. The operator norm is bounded by the Frobenius norm, so ||E||₂/(n μ_j)→1 in probability, since ||J_n||₂=n. A union bound gives the simultaneous statement for both globally uniform tie choices using the same two operand arrays. The norm is stated in **root ulps**: multiply by w/H to get sum units, or 1/H in average units. For individual dots, the same second-moment trap and scalar Chebyshev give probability ≥7/8−1/μ_j that both policies are at least μ_j/2−3/2 ulps away from the correctly rounded sample dot, as in 2cbf30a9…, with the small exact cross term only nonnegative in the true target. The bias is in the negative direction for this family and is not modeled as independent sign noise.

## 4. Replay and scope

Run python3 verify_dense_pairwise_rne_iid_two_factor_matched_bias.py. The replay verifies exact integer p-grid product routing across small complete factor alphabets, the exact Bernoulli-sum initial traps, and truncated analogs with both factor flags, including two replacements hitting the same product. Exact toy probability laws are evaluated for both global tie choices under the **same** input law, with separate accounting for the cross correction. The actual asymptotic precision/width constants are verified symbolically as in 2cbf30a9… and no enormous-width numerical experiment is claimed.

The contribution concerns the deterministic standard nearest balanced tree under specified distributions. It does not assert an exponent or rank lower bound, a property of all parallel summation schemes, broad hardware numerical instability, or a contradiction to stochastic/probabilistic error bounds under their own input hypotheses. The reviewed primary prior remains [Hallman–Ipsen](https://arxiv.org/abs/2203.15928) and [Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796); the rare-tail amplification constructs a dependent *roundoff* pattern out of fully independent actual data, not a preselected adversarial rounding tape.
