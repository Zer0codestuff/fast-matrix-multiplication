# Balanced nearest-even summation can acquire unbounded bias on iid positive one-binade data

There is a family of iid **positive, single-binade, exactly stored binary inputs** for which ordinary balanced nearest-even pairwise averaging converges to the same even grid point while the true mean is Ω(log p) ulps above it. This holds for every sufficiently large precision p, choosing the input law accordingly. At explicit finite dyadic width w with p=Θ(log w), the ordinary result is already Ω(log p)=Ω(log log w) ulps wrong with probability at least 15/16−o(1); its expected signed error has the same order. No cancellation, changing physical binade, exotic exponent, non-iid adversarial schedule, or product-rounding error is needed. The same lower bound applies to nearest-odd after a parity translation of the inputs. This is separate from the uniform-mantissa one-ulp example 1cd4feac…: it is a worst-distribution construction, not a practical cutoff or a claim that the large constants are sharp.

The mechanism is a sequence of increasingly rare positive tails, each adding a fixed amount to the expectation. At the width where a fresh tail first has a non-negligible chance of occurring, almost all isolated occurrences have rounded away without moving the attractor. The proof gives an explicit power-scale separation, not a nonconstructive nested limit.

## 1. Integer-grid trap and exact single-defect disappearance

Work relative to an even preferred 0 on the uniform nonnegative integer grid; each node takes nearest-even of the average of its two child counters. All values remain between their input extrema. For one zero input, g(x)=RN_even(x/2) satisfies g(x)≤2x/3 at every integer x≥1: it kills x=1, halves x=2, and for x≥3 use x/2+1/2≤2x/3. If both inputs are positive, the square of the output is at most the sum of input squares. With M₂=E X² and s=P(X≠0)≤M₂,

    M₂′ ≤ [8/9+(10/9)s] M₂ ≤ [8/9+(10/9)M₂] M₂.
 
In particular once M₂≤1/16, one update contracts M₂ by at most 23/24. This proves stable attraction to 0 at all subsequent widths.

Sharper literal claim when following one isolated positive counter z through l all-zero siblings: if z<2^(l−1), then the result after l rounds is exactly zero. Indeed each nearest rounding costs ≤1/2, so g^(l−1)(z)≤z/2^(l−1)+(1−2^(−(l−1)))<2. Its integer value is 0 or 1, both mapped to 0 by the last g. Also for any tree with R leaves all having identical normalized grid, an unrounded relative average gets at most 1/2 in absolute error from each level by counting its subtree weights. If only J leaves are nonzero, at most J nodes per level have nonzero input to their addition; the total root error is then at most J, by summing the geometric weights. These are deterministic gate-by-gate bounds, requiring no independence of rounding errors.

## 2. One rare-tail bridge adds positive mean at a bounded probability cost

Suppose a baseline iid law is supported on {0,…,D₀}, where D₀≥16 is dyadic, and its pairwise result at width 4D₀ has second moment ≤1/16 around zero. It need not be exactly zero at that width. Put

    D=D₀^128,    B=D/D₀³,     N=4D,     η=1/(32D).

Independently at each of N leaves, with probability η replace a baseline draw by D. The new law has mean μ′=(1−η)μ+1/32≥μ+1/64, since μ≤D₀≤D/2. We prove that the *new* pairwise result at width N=4D again has second moment ≤1/16, allowing iteration.

Use disjoint B-leaf blocks. Sample all baseline leaves first, then all independent replacement flags. Let L count all replacements and let K count blocks whose hypothetical result without any replacements is nonzero. These are independent binomial counts: K depends only on the disjoint baseline blocks; L only on the new flags. Put J=L+K. Since B/ (4D₀) has log₂ ratio 124 log₂ D₀−2 ≥119 log₂ D₀, and (23/24)^17<1/2, the stable-trap estimate gives baseline block nonzero probability at most D₀^(−7)/16. Thus

    E L=1/8,       E K≤(1/4)D₀^(−4),       E J<13/100.

A replacement-containing block with l replacements has relative output at most (D/B)l+D₀+(log₂ B)/2 by the exact average plus its generic level error bound. A block without replacements has baseline output at most D₀, and is zero unless counted by K. At most J block outputs are nonzero. Therefore the full output X is at most its average block output plus J, and
 
    X ≤ [1+D/N+(D₀+(log₂ B)/2)B/N] L + [1+D₀ B/N] K
      ≤ (4/3)J.

For the last inequality, D/N=1/4; log₂ D₀≤D₀/4 gives (D₀+(log₂ B)/2)B/N ≤133/(32D₀²)≤133/8192<1/12. Also D₀ B/N=1/(4D₀²). Further, X=0 whenever J≤1. For a single anomalous block, whether it contains one replacement or a nonzero baseline root, its stored counter is less than half of N/B by the same coefficient bounds before adding J. The exact single-defect disappearance for the remaining log₂(N/B) levels therefore applies. With no anomalous block this is immediate. Hence, using independent Bernoulli summands of J,

    E X² ≤ (16/9) E[J² 1_{J≥2}]
          ≤ (32/9) E[J(J−1)]
          ≤ (32/9) (E J)² < 1/16.

This is the advertised bridge. In particular it avoids the false move of assuming hypothetical nonzero baseline blocks or replacement collisions never occur.

## 3. Explicit amplification and embedding in actual floating point

Start with point mass at zero, D₀=16, then repeat §2 with D_j=16^(128^j), so after j steps μ_j≥j/64 and the ordinary normalized pairwise result at width 4D_j lies in the same 1/16 second-moment trap. In particular at that width its expectation is ≤1/4, while the exact sample average has expectation μ_j. Thus the deterministic rounding bias is at least μ_j−1/4 ulps in magnitude and the MSE at least (μ_j−1/4)² for large j. For a directly visible error, the sample average Y obeys Var(Y)≤D_j μ_j/(4D_j)=μ_j/4 because each leaf is between zero and D_j. Chebyshev gives P(Y<μ_j/2)≤1/μ_j. The computed average is exactly 0 with probability ≥15/16, by its second-moment trap. So with probability ≥15/16−1/μ_j its error from the exact average is at least μ_j/2 grid ulps, and its error from the correctly rounded sample average is at least μ_j/2−1/2 grid ulps.

Choose binary precision p≥log₂ D_j+3=4·128^j+3, H=2^(p−1), and translate counters by K₀=5H/4, an even integer. Map each leaf to (K₀+X)/H. This is strictly inside [1,2), since H≥4D_j. Every intermediate average remains inside the initial positive binade by monotonic nearest rounding; within it the physical grid is spacing 1/H and translation by K₀ preserves ties-even. Equivalently implement each node as precision-p RN(a+b) followed by exact halving; now the unhalved sum is in [2,4), with spacing doubled, so the normalized operation is exactly the same grid-nearest average. No overflow or underflow since all quantities can stay within these two ordinary binades. A dot product can realize these leaves by multiplying by the exactly stored 1, so initial product error is identically zero. This also embeds into a matrix product with a shared all-ones right factor.

For p_j=4·128^j+3, w=4D_j, indeed p_j=log₂ w+1. For any larger requested fixed p select the largest j with 4·128^j+3≤p and use the same embedded integer law, giving μ_j=Ω(log p). Once inside the trap, the computed counter converges in law to K₀ for every larger dyadic width while the exact average tends to K₀+μ_j in grid units by the LLN. Shifting K₀ by one produces the identical counter dynamics for a fixed nearest-odd rule. Thus neither *fixed* tie parity has a precision-independent absolute bias constant over all iid single-binade laws. This does not exclude intelligent context-dependent tie control such as df5668fa…, or compensation/extra precision.

## 4. Replay and prior scope

Run python3 verify_pairwise_rne_iid_unbounded_ulp_bias.py. The replay verifies the exact bridge constants, the dyadic width/exponent bookkeeping, and small-grid analogs with full exact pairwise law rather than materializing huge theoretical widths or distributions. It separately checks nearest power-two halving and the deterministic nonzero-leaf traffic bound in exact integer examples.

[Connolly–Higham–Mary](https://doi.org/10.1137/20M1334796) is primary prior on deterministic sequential stagnation and probabilistic rounding, and [Hallman–Ipsen](https://arxiv.org/abs/2203.15928) on error bounds on computational summation trees. The construction above uses no swallowed tiny addend against a macroscopic running total: the physical tree averages values in one common binade, each iteration forming rounded averages of comparable magnitudes. The claim is an iid distributional lower family for the ordinary balanced arithmetic tree, not a worst-case lower bound for all summation algorithms or a counterclaim to a bound assuming zero-mean rounding innovations.
