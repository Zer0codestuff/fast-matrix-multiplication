# A nearly sharp mantissa entropy threshold for rare rounding midpoints

Local B refinement of 6c265a5d… §2, independent of the APSP lower. The uniform-lattice midpoint bound survives quite narrow or uneven relative mantissa distributions, but combined min-entropy near only one significand can force exact ties on **every** realization. No smooth-density assumption on mantissas and no absolute noise scale. In the robust positive algorithms this parameter prices only the exceptional exact-rounding branch; it is not a claim about cost of extracting dominant exponents.

## 1. Statement

At a fixed selected output choose any coactive lane attaining dominant binade exponent sum D, predetermined by the fixed input exponents. With H=2^(p−1), after conditioning on all other lanes its scaled signed contribution is
```
        Z = S/2^D = R + σ X Y/H².
```
Mantissas X,Y have values in the ordinary p-bit integer range {H,…,2H−1}; signs and exponents are fixed, |Z|≤4w. Conditional on what was revealed, assume X and Y independent and their largest atoms are ≤1/K_X and ≤1/K_Y. Write K=max(K_X,K_Y). For t≥1, δ=2^(−p−t−1), and an absolute C,
```
 Pr(dist(Z, midpoint set) ≤ δ OR |Z|≤2/H)
    ≤ C (p+log(2w)) [ (H/K)·2^−t + pH/(K_X K_Y) ].
```
The exact midpoint event alone also satisfies the same bound without the first term (set δ=0). Ideal p-bit normalized exponent model, both signs, true ties included. Conditional R is arbitrary. In particular combined min-entropy b_X+b_Y above p by sufficient logarithmic slack suffices for rare ties, provided the midpoint tolerance t also exceeds the entropy deficit p−max(b_X,b_Y) with enough slack. For both uniform K_X=K_Y=H it recovers the earlier direct clipped lattice theorem. No runtime implication alone: a rare fallback still uses a suitable upper/certifying main pass to find the scale and leading bits.

The combined min-entropy threshold `b_X+b_Y≈p` is necessary up to the logarithmic overhead: there are independent samples with b_X+b_Y=p−7 and **every realized output is exactly a p-bit midpoint**, already on a positive width-two dot. Thus one cannot prove rare ties from high individual significance p or from about p/2 random significand bits per dominant operand without accounting for total effective min-entropy.

## 2. Conditional proof with nonuniform atoms

Choose the progression variable to have larger K, relabeling X,Y if needed so K=K_X. Each admissible progression position now has probability ≤1/K, rather than 1/H. Conditional on Y, step magnitude of Z vs X is ≥1/H, so |Z|≤2/H costs O(1/K). For any midpoint with bin index j≥−(p−1) (below that is already covered by the low exception, since δ<1/H), restrict X to each of the two signed binade intervals enlarged by δ; each preimage has length L_j=O(H2^j), including endpoints. Let N=H2^j∈Z, g=gcd(Y,N), D′=N/g, η=δH/2^j. The clipped progression moves through equally spaced phase points with period D′ as before, and a circular arc of length 2η meets ≤2ηD′+2 points per period. Consequently the conditional mass is at most
```
      ((L_j/D′)+1)(2ηD′+2)/K
         = O((δ H²+g+1)/K).
```
Only the atom cap for X was used. For Y, N is a power of two, so g≤2^v₂(Y), and the **whole binade** integer range for Y contains exactly H/2^r multiples of 2^r for each 1≤r≤p−1. Thus
```
       Pr(2^r | Y) ≤ min(1, H/(2^r K_Y)),
       E[2^v₂(Y)] ≤ 1 + Σ_{r=1}^{p−1} 2^(r−1) Pr(2^r|Y)
                   ≤ 1 + (p−1)H/(2K_Y).
```
Use K_Y≤H to absorb the unit term. Average, sum O(p+log w) binades and the two signs, include the low case, and substitute δ. This also proves the bound for exact ties with δ=0. No restrictions on which mantissa values carry the large atoms, no averaging over exponents, no asymptotic real-phase approximation. Independence is conditional because conditioning on other lanes must not allow them to encode the dominant mantissas' choice.

If instead each dominant mantissa is uniform on a consecutive interval of K_X and K_Y words, respectively, the divisibility probability is ≤2^−r+1/K_Y, and the same proof sharpens the per-bin gcd contribution to O((p+H/K_Y)/K_X), choosing X,Y order as desired. Near-midpoint rareness still follows if the joint entropy significantly exceeds log₂ H, even where absolute perturbations of the operand are minuscule. This sharper consecutive-window estimate concerns not necessarily exact ties; the following obstruction uses sparse allowed mantissa sets.

## 3. Sharp exact-midpoint construction at combined entropy p−7

Let p=2r+1 for r≥4, H=2^(2r), and choose X,Y independently uniformly from
```
           { H + j·2^r : 0 ≤ j < 2^(r−3) }.
```
These are normalized p-bit integer mantissas, each with min-entropy r−3. Both are divisible by 2^r, and XY/H² is an exact integer multiple of 1/H in [1,(9/8)²). Add a second constant positive lane of product 1/(2H) (two powers of two supply it). The exact output lies in [1,2), on the midpoint grid `(integer+1/2)/H` **for every realization**. All lane signs can be positive and the true dominant exponent is the first lane. Hence exactly under p-bit RNE one needs the tie rule on all outcomes even though each dominant input still has ≈p/2 random bits. This is a count/rounding phenomenon, not resulting from cancellation, very wide binade spread, or conditioning on the answer.

For narrowly supported consecutive uniform mantissas one gets a related *near*-midpoint mechanism: take X=H+s,Y=H+u with s∈[0,K_X),u∈[0,K_Y), and add the same 1/(2H) lane. The distance to the intended midpoint is exactly su/H² when K_X+K_Y is small enough to stay in [1,2) (and K_XK_Y/H²<1/(2H)); so all samples fall inside δ if K_X K_Y≤δH². This indicates why weak relative perturbations that randomize far less than one word in total need not clear the exceptional branch. It does not assert that short contiguous intervals make all samples **exact** ties.

## 4. Sharp p² factor for conditional signed ties, even with perfectly uniform normal mantissas

The two p factors in the **uniform signed** bound at constant width are genuinely needed as a conditional, exponent-uniform guarantee. Take H=2^(p−1), X,Y independent uniform integers in [H,2H), and exact normalized output
```
           Z = XY/H² − 2 .
```
A p-bit dot realizing it has one uniform positive dominant lane and two fixed negative unit products of the same binade exponent sum; divide all inputs by 2 if desired to bound their magnitudes by 1, shifting every output and midpoint by the same binary power. The other lanes are fixed here, so this is sharpness of the **conditional** upper (not a lower for all three lanes having independent uniform mantissas).

For p≥24 restrict Y to [5H/4,3H/2) and put r=v₂(Y), with 3≤r≤floor((p−1)/2). This half-open interval has exactly H/2^(r+3) words of valuation r: the endpoints are multiples of 2^(r+1). For each j in [−p+2+r,−4], the X producing positive Z∈[2^j,2^(j+1)) form a real interval in [H,2H) of length
```
          2^j H²/Y ≥ (2/3) H 2^j .
```
Let s=p−2+j−r≥0. The words of valuation v₂(X)=s form one residue class modulo 2^(s+1)=H2^j/2^r, so this interval contains at least (2/3)2^r−1≥2^(r−1) such words. For them
```
     v₂(XY−2H²) = r+s = p−2+j,
     v₂(Z)      = j−p .
```
The first equality uses v₂(2H²)=2p−1, which is higher. Thus within binade j, Z is an odd multiple of 2^(j−p), exactly a p-bit round-to-nearest midpoint (rounding spacing there is 2^(j−p+1)). Distinct j bins are disjoint. There are at least p/3 choices of r and p/4 choices of j for each r at p≥24. Each r,j contributes ≥H/16 favorable (X,Y) pairs; therefore
```
         Pr(Z is exactly a p-bit midpoint) ≥ p²/(192 H).
```
The signed upper in 6c265a5d… including precisely the exact-tie case gives O(p²/H) at fixed w, so this establishes **Θ(p²2^−p)**. No ties are introduced by actual rounded arithmetic in the construction; these are exact stored-dot values before the final round.

By contrast a single unshifted product Z=XY/H² has exact midpoint probability Θ(p/H). The uniform upper follows by checking its two possible positive binades j=0,1. For the lower count, restrict both X,Y to [H,5H/4), so Z∈[1,2). For each r=2,…,p−4 choose v₂(Y)=r and v₂(X)=p−2−r; these valuations produce v₂(Z)=−p, an exact midpoint. Each such pair of valuation classes has H/32 pairs (the endpoints are aligned to the corresponding periods), giving Ω(p/H) pairs after division by H² and summing Θ(p) choices. The extra p factor in the width-three signed example comes from genuine cancellation opening p negative binades; it is not an artifact of a loose upper bound or a continuous approximation. We found no primary prior proving this paired conditional intensity comparison; it is a scalar scoped result, not a rank or hardware performance claim.

## 5. Reproduction

Run `python3 verify_selected_mantissa_entropy_midpoints.py` for the entropy threshold (21,844 forced exact ties, 33,344 narrow near-midpoint cases and 8,160 nonuniform scalar cases), and `python3 verify_selected_uniform_exact_midpoint_intensity.py` for the uniform examples. The latter uses exact residue intervals and independent exhaustive p-bit pair enumeration at small p, checking that the signed count has the additional negative-binade contribution.
