# Relative mantissa smoothing does not remove APSP hardness, but it does remove rounding ambiguity

Local B synthesis, on the **same selected product** in both statements. Extends 9d00a7c0… from worst-case values to expected work under independent uniformly random p-bit mantissas in a separately fixed adversarial exponent bin for each input cell. In this **relative** noise model, pinning just the output's dominant term scale makes p-bit midpoint ambiguity uniformly rare, even with signs and polynomial exponent span. The bottleneck survives because the dominant scale for each edge is itself a tropical computation. This does not contradict the earlier additive/density smoothed output-linear theorem on a common bounded range.

## 1. Model and smoothed hardness on every mask

Use p significant bits, put H=2^(p−1), and choose each nonzero input significand independently uniformly in {H,…,2H−1}; its sign and binade exponent are adversarial fixed. Thus a normalized input is σU2^v with U∈{1,1+1/H,…,2−1/H}, or zero if the fixed cell is zero. Exponent magnitudes may be polynomial in E, so each uses O(log E) bits; arbitrary actual tiny powers do not cause underflow in this model. p may be Θ(log E), large enough for any stated positive side. Uniform guarantees over adversarial fixed exponents are different from merely averaging arbitrary exponent choices or common absolute noise.

The universal APSP reduction uses integer min-plus block weights A,B in [−M,M] or +∞. For each distinct **physical** cell in a coloring, independently sample its fresh U or V and encode
```
  Xᵢl = Uᵢl 2^(−g(Aᵢl+M+1)+2),      Y_lj = V_lj 2^(−g(B_lj+M)−1),
  g=ceil(log₂ w)+5.
```
Here Aᵢl or B_lj is the logical weight at that physical vertex's color; repeated physical clones share exponents, **not** mantissas. Infinite entries can be zero. If strictly positive inputs are required, replace +∞ by an integer sentinel Q_∞>3M+1 and choose encoding range H₀≥Q_∞ (using H₀ rather than M in the shifts only). Any lane involving a sentinel then has weight >2M; decode any output min beyond 2M as +∞. With either convention all nonzero inputs are ≤1, as the minus one on the B exponent holds even at B=−M or its shifted analogue.

For finite min-plus h=−m−2M−1 (or the H₀ shift), the largest binary product power is 2^(gh+1); all product mantissas U_l V_l belong to [1,4). Thus even with **arbitrary realizations** in those bins,
```
      2^(gh+1) ≤ S < 4w·2^(gh+1), 
      2^(gh) ≤ any factor-two z < 2^(g(h+1)).
```
The exact min entry is read by floor of the normalized output exponent divided by g, treating zero/infinite sentinel appropriately. Any physical witness of the selected color pair returns that same min although its product mantissas differ. This is the same already known large-base weight separation idea, not a smoothed complexity assertion from prior scalar methods.

Consequently §§2–4 of 9d00a7c0… apply if the hypothetical algorithm has expected time O(E^(1−δ) w polylog E) **uniformly over fixed exponent/sign/zero patterns**, with all-output correctness ≥2/3 over this mantissa law and any algorithmic randomness (or always correctness). Draw mantissas anew per call and amplify when desired. If using a mutable or random access algorithm, use lazy sampling of each physical cell on first read, memoized so later reads are consistent. The adaptive first read of a previously unsampled cell sees the correct independent uniform distribution. Minting its exact p-bit mantissa/exponent takes O(1) words. No independent draws for unvisited cells must be done; if literal materialization is preferred, the earlier probe bound also persists:
- With zero support allowed, compare pattern X≡0,Y in uniformly sampled [1/2,1) bins, vs a pattern with exactly one X cell in [1/2,1), leaving all Y and other X cells coupled. Outputs at some incident edge differ (zero/nonzero) for all coupled mantissas. First read probability ≥1/3 follows from correctness and coupling just as before, giving expected Ω((|L|+|R|)w) total.
- For strictly positive support, use a base X bin v=−B, Y bin v=−1 for B>ceil(log₂(8w))+3 and flip just one X bin to −1 on the comparison instance. The relevant base dot is <2w·2^−B, while the changed dot is ≥1/4, so their factor-two acceptance ranges are disjoint; same coupling works irrespective of the particular mantissas. This costs only logarithmic exponent gap for the probe bound.

Thus a true exponent saving under **relative** mantissa smoothing on all adversarial exponent patterns implies truly subcubic randomized integer APSP for the same uniformly accessible mask-family scope. In fact the encoding is robust to *any* per-entry mantissa distribution supported in the specified bins, with independence serving only to match the tested average-runtime class, not the min-plus decoding. No claim is made for independent absolute perturbation followed by storage, which would generally overwrite the encoded exponentially small input powers.

## 2. A signed scalar anti-midpoint theorem, uniform in every fixed exponent pattern

For a fixed output with at least one coactive lane, let D=`max_l(v_{X,l}+v_{Y,l})`, using the actual binade exponents and excluding zero inputs. (This D is exactly M in 3d7f077d… §1.) Define Z=S/2^D where S is the exact **signed** stored dot. Then |Z|<4w. Fix a lane attaining D, and condition on all terms except its two independent stored integer mantissas. One has exactly
```
      Z=R + σ X Y/H²,
      X,Y independent uniform integers in [H,2H),   σ∈{−1,+1}.
```
R is arbitrary; no restriction on its fractional or dyadic size is needed. There is an absolute C such that, for t≥1 and δ=2^(−p−t−1),
```
 Prob(dist(Z, p-bit midpoint set) ≤ δ OR |Z|≤2/H)
       ≤ C(p+log(2w)) [2^−t + p·2^−p].
```
Midpoints include both signs; zero itself is separately captured by the low-magnitude exception. The positions of all p-bit normal input and output binades are exact powers of two and arbitrary finite exponents are permitted. Multiplying back by 2^D preserves the p-bit midpoint set, so this is precisely a relative-to-dominant-term margin for S, not merely a Fourier limit as p→∞.

Proof. Given Y, varying X by 1 moves Z by |Y|/H²≥1/H, monotonically. An interval around zero of length O(1/H) therefore hits O(1) of the H equally likely X values. Any midpoint with magnitude less than 1/H that is within δ is already covered by this low exception (δ<1/H). Remaining midpoint binades j range from −(p−1) through ceil(log₂(8w)); enough to cover any nearby midpoint even at a binade boundary. A positive or negative midpoint in bin j is on spacing s_j=2^j/H at a half-integral index. The test that Z is within δ of **some** such midpoint implies both:
- Z lies inside the corresponding signed binade enlarged by δ (two intervals);
- the circular phase of Z/s_j lies within η=δ/s_j of 1/2 modulo 1.

Apply the tests together, not a whole-bin phase probability to each tiny bin. Conditional on Y and R, each enlarged interval clips the X progression to at most C₁ H2^j+2 contiguous X positions, because step magnitude≥1/H, the interval length is O(2^j+δ), and H2^j≥1. Put N=H2^j∈Z≥1 and g=gcd(Y,N). The phase step is ±Y/N, so a period consists of D′=N/g equally spaced circle positions. In each full or incomplete period at most 2η D′+2 positions meet the arc test, including ties or an arc crossing zero. A clipped block of length L≤C₂ H2^j therefore has conditional probability at most
```
       ((L/D′)+1)(2ηD′+2)/H
       = 2η L/H + 2η D′/H + 2L/(HD′) + 2/H
       ≤ C₃ (δH + g/H + 1/H).
```
Here L/H=O(2^j), D′/H=2^j/g and L/(HD′)=O(g/H). Sum the two signs. Since N is a power of two, g≤2^v₂(Y), with expectation (p+1)/2 for uniform Y in [H,2H). Indeed each valuation r=0,…,p−2 contributes expected 1/2 and Y=H contributes 1. Average, then sum O(p+log w) binades and the O(1/H) low case. All estimates are uniform conditionally on R, σ, dominant lane choice, zero patterns and all fixed exponents. The proof does not need joint phase independence across outputs, convergence to Haar, or bound on the gap between input exponents.

## 3. Correct rounding via counted tropical, under the same signed law

The construction in 3d7f077d… §3 extends to signed data as a **certificate**, even without assumptions on cancellations: split the bit/residue profiles into the four input sign pairs, reconstruct the signed high contribution at exponent ≥D−L, and bound the absolute unknown tail by wp² 2^(D−L−1). Here use L=p+t+ceil(log₂(wp²))+2 (one extra bit), so the symmetric interval around the high contribution has diameter ≤2^(D−p−t−2). Compute D by a selected max-plus on input absolute leading exponents; no data-dependent support change is introduced. Adjacent midpoint proximity is sufficient for certificate failure; the low exception in §2 includes exact cancellation and handles the absence of immediate nonzero neighbors of the ideal zero. Genuine ambiguities are always rounded by exact sparse binary limb accumulation in Õ(w) word time per edge (not proportional to the raw exponent span); cf. d54d91cb… §3. Every output is therefore correctly rounded, even on an unlucky input.

Take p≥C₀ log E and t=ceil(C₁ log E), with fixed C₀≥C₁+4 and C₁ large enough relative to the width exponent. By §2 and a union/expectation bound, all E certificates pass with probability 1−E^−c and fallback costs o(E) in expectation uniformly over adversarial exponent/sign/zero patterns. The remaining paired *word operations* are a polylog number of exact counted tropical calls plus Õ(E) algebra/setup overhead (input conversion charge as above). This is an upper reduction to counted min-plus, not an algorithm known to beat the APSP lower in equal input regime. For factor two and nonnegative signs the same-mask randomized reciprocal-uniform max sketch already gives the matched oracle equivalence without a margin promise (f4fce883…). Section 2 adds that even exact p-bit rounding rarely needs a delicate midpoint step in the relative law; **finding the edgewise exponent scale is where APSP information resides**. The simpler absolute-range smoothed output-linear ordinary-float result remains compatible: its law is not these adversarial relative bins.

## 4. Prior distinction

The min-plus encoding/graph quotient uses prior scalar and APSP equivalence sources cited in 9d00a7c0…, and the log-price route cites Chan–Vassilevska Williams–Xu in 3d7f077d…. The anti-midpoint proof here directly uses signed binade clipping and a gcd bound on the exact uniform stored lattice; it is separate from known continuous phase equidistribution or the Fejér analysis in b3ff46b7…. No novelty claim for modular arithmetic, general smoothed analysis, or independent ordinary fixed-exponent floating operation lower bounds.

## 5. Reproduction

Run `python3 verify_selected_relative_mantissa_smoothing.py`. It includes 131,040 exact scalar mantissa pairs, 42,624 signed clipped progression checks, 12 exact cancellation families, 6,075 factor-two/correct-rounding min-plus decodes with independent random mantissas and strictly positive sentinels, and 200 signed counted-window certificates against exact Fraction outputs. In the signed replay 177 certified, 23 were correctly kept for fallback. This finite replay is not a scaling benchmark; the uniform conditional bound and one-query decoding are given in the proof.
