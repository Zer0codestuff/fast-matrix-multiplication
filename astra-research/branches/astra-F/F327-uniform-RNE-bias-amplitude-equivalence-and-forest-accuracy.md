# F327 — Uniform exact-RNE bias/amplification equivalence, and sharp forest accuracy at every product count

**Model.** Exact linear maps before and after the bilinear product slots, continuous inputs in the unit balls (equivalently dense dyadic inputs without a precision cap on input storage), ideal unbounded exponent. Each real scalar product is correctly rounded to nearest, ties-to-even, in binary precision \(p\); for a complex product oracle the exact complex scalar is rounded componentwise in that precision. Inputs and outputs use the Euclidean norms over their corresponding native field. No claim for a fully rounded linear SLP, fused multiply-add, or real-only input queries of arbitrary complex tapes. Below \(u=2^{-p}\).

## 1. Uniform theorem, even if the tape changes with precision

For any nominal bilinear tape of at most \(R\) products and any continuous target map on the input balls, let \(\beta\) be the worst output bias of that tape with exact products, and \(E_p\) the worst output error with the isolated correctly rounded products. Merge proportional product forms whenever their factor of proportionality is a signed power of two (real) or a power of two times a Gaussian unit (complex), multiplying the output coefficient by that factor. Actual RNE and the nominal bilinear map are both unchanged under merging; drop zero effective groups. Let \(\Gamma\) be the maximum product of the three Euclidean factor norms of the merged tape, with \(\Gamma=0\) if empty.

**Uniform equivalence.** There is an explicit \(p_0(R)\) independent of any coefficient, target, bias, field or input dimensions such that for \(p\ge p_0(R)\),
\[
 E_p \ge \tfrac14 u\Gamma,\qquad
 \beta \le (1+4R)E_p,\qquad
 E_p\le\beta+Ru\Gamma .
\]
Thus at fixed product budget the actual worst error is comparable to bias plus unit roundoff times amplitude, even if every coefficient of the tape is selected as a function of \(p\). F324 needed a tape-dependent threshold for arbitrary proportional ratios; this version removes that dependence. With pairwise nonproportional forms F324's better all-\(p\) constant remains available. The upper merely sums standard scalar rounding envelopes; the lower realizes one effective product's actual RNE discontinuity without varying roundoff signs artificially.

## 2. Coefficient-uniform single-jump proof

Fix \(R\) and \(M=2R!\). If \(2^p>(R+1)M\), the interval \(2^p<q<2^{p+1}\) contains \(R\) odd integers \(q_i\equiv1\bmod M\) in arithmetic progression with spacing \(M\). Any common prime divisor of two would divide \((i-j)M\), and every prime divisor of that integer divides \(M\), so the candidates are pairwise coprime. This provides a concrete \(p_0(R)=O(R\log(R+1))\); it is deliberately not optimized. An odd denominator \(b>1\), however chosen as a function of \(p\) or of the tape, divides **at most one** candidate.

For a target nonzero product form let \(L=\|\alpha\|\|\beta\|\) be its exact input maximum. Choose a real positive midpoint \(m=2^{e-1-p}q_i\) in the full binade immediately below that containing \(L\) (\(2^e\le L<2^{e+1}\)). Then \(m<L\) and the target halfgap is \(u\,2^{e-1}\ge u L/4\). For any real non-dyadic magnitude \(c=2^v a/b\), \(a,b\) coprime positive odd, a dyadic midpoint \(m\) can be sent to a midpoint by \(c\) only if \(b\mid q_i\) when \(b>1\), or if its odd significand \(a q_i\) still has \(p+1\) bits when \(b=1\). That last possibility is excluded for \(a>1\) since \(a q_i>2^{p+1}\); the power-of-two ratios were already merged. Irrational ratios cannot map a nonzero dyadic midpoint to a dyadic value. With at most \(R-1\) rivals, at least one candidate avoids every such proportional tie, uniformly even when a rival is chosen to hit a specific candidate for each new \(p\).

Over the complex field, choose the target product value \(z=m+i\eta\) with \(|z|<L\) and \(\eta\) small and generic. A competitor proportional by \(c=a+i b\) has real/imaginary parts \(am-b\eta,bm+a\eta\). If both \(a,b\ne0\), these vary with \(\eta\), so avoiding their countably many midpoint pulls is automatic at a generic choice. If exactly one is zero then one part still varies and the other is a real multiple of \(m\); use the selected mantissa against the corresponding ratio. The pure dyadic Gaussian-unit alternatives have already been merged, since RNE swaps real/imag parts and changes signs exactly across those units and scales. Choose \(\eta\) not itself a midpoint. Thus only one component of the target product will jump, while each proportional competitor is continuous at the selected point. A real pure sign or exponent reversal remains within these cases.

The F324 level-set argument now fixes this target scalar exactly through interior inputs, choosing the remaining input coordinates generically to avoid all **nonproportional** competing products' midpoint values. In the complex case the holomorphic chart of a nonzero rank-one bilinear product gives nonconstant real/imaginary component restrictions for every nonproportional competitor: their complex function is nonconstant, and a nonconstant holomorphic map has both nonconstant components. One can avoid the countable bad analytic level sets before taking the crossing. An exact continuous rescaling of one input moves the target scalar through the real midpoint and can hold its imaginary part fixed in the complex chart. The target rounded product's output jump is \(hW_t\) in the output space, and the continuous target map (not necessarily the nominal tape) cannot cancel a jump. One of the error one-sided limits has norm ≥\(h\|W_t\|/2\ge uL\|W_t\|/4\). One-sided cells can be approached by dyadic inputs of arbitrary precision. Maximize over merged atoms to get the first bound of §1. The second follows from \(\beta\le E_p+\|{\rm rounded\ tape}-{\rm nominal\ tape}\|_{\rm worst}\le E_p+Ru\Gamma\); the third is the reverse triangle. Exact mapping impulses at ties are unnecessary anywhere.

## 3. Application: full product-count minimax accuracy for forest matrix pencils

For a fixed target, if the optimal amplitude among rank-\(\le R\) approximants with bias at most \(\varepsilon\) is \(\Theta(\varepsilon^{-\gamma})\), the previous theorem gives 
\[
 \inf_{\text{tape count}\le R} E_p=\Theta\big(u^{1/(1+\gamma)}\big).
\]
For the lower, the merged tape remains at count ≤\(R\); \(\beta=O_R(E_p)\) and \(E_p\gtrsim u\Gamma\) jointly force the result when \(E_p\) is small. This is uniform in the nominal tape, including proportional products and choice of coefficients separately at each precision. Upper choose approximation bias \(\asymp u^{1/(1+\gamma)}\) and evaluate with the rounded-product oracle. If the conditioning amplitude is bounded at the exact count, \(\gamma=0\) gives \(\Theta(u)\) for any nonzero target (amplitude bounded below for a near tape of fixed count). If rank-\(\le R\) pencils are not admissible in a neighborhood, the uniform bias-error equivalence shows even actual product-rounding tapes cannot recover this deficit with vanishing error.

Apply the F326 theorem to \(xI_D+\sum_{e\in E}y_eE_e\) from a bipartite forest with \(D\) vertices, \(P=|E|\), and maximum matching \(\nu\). This is a literal restriction of matrix multiplication, with exact rank \(D+P\), border count \(D\). The exact minimax phase diagram over **native real or native complex inputs** is
\[
 \inf E_p \asymp
 \begin{cases}
  1,& R<D,\\
  u^{1/2},&D\le R<D+P-\nu,\\
  u^{2/3},&D+P-\nu\le R<D+P,\\
  u,&R\ge D+P .
 \end{cases}
\]
The two intermediate count bands are exact, even for arbitrarily chosen precision-dependent coefficient factorizations; upper companions use rational factors. In particular removing a single counted product at a genuine matching-number threshold changes the exponent, not merely a multiplicative constant. Deriving these bands by treating arbitrary perturbation signs as actual RNE would not be sufficient; §2 is the missing uniform rounding witness. The same bridge yields the earlier F325 real/complex pencil and all F326 tensor-power minimum-count accuracy exponents, now with no separate nonproportionality proof for the primitive tape.

## Replay, prior and limits

Run `python3 f327-replay/check_uniform_proportional_RNE_isolation.py`. It computes pairwise-coprime odd mantissas exactly at caps 2,4,8,12,24 and two precisions each, designs adversarial proportional ratios **depending on each precision** to cover the first \(R-1\) candidates, proves the remaining target stays isolated (including pure-imaginary and mixed-phase competitors), and observes exactly one LSB jump in a rational componentwise RNE simulator. F326 separately certifies the exact forest upper constructions and phase-band counts. The standard local nearest-rounding midpoint and arithmetic are elementary prior; this is a uniformity extension of F324, not a priority claim on binary rounding itself. [Miller](https://epubs.siam.org/doi/10.1137/0204009) treats a different end-to-end stability criterion. No claim for real-only probing of arbitrary complex tapes, fully rounded coefficient generation, or realistic fixed exponent/format effects. No publication.
