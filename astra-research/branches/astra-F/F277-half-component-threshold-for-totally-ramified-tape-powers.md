# F277 — Half-component threshold in totally ramified multiplication-tape powers

**Theorem.** Choose an odd prime p and d≥2 with d | p−1 and p≥4d−2. Let s=2m<p, take p-units u_i with distinct residues up to sign, and choose L≥5. Put c_i=p^L u_i, let g(x)=x^d−p, and define the integer monogenic order
    A_Z=Z[x]/F(x),    F(x)=P(g(x)),  P(w)=∏_i (w²−c_i²).
Let T be its multiplication tensor (not 0/1 and not full ordinary MM). In the h-th tensor power of A over Q_p, the CRT has b_h=s^h d^(h−1) copies of the same tame totally ramified degree-d field. Its exact rank is (2d−1)b_h. Put
    a_h = h(s−1)L + (h−1)(d−1)/d.
The minimum denominator depth among rank-optimal tapes is ceil(a_h). At slack t<b_h/2 any tape still needs depth at least floor(a_h). At slack b_h/2 there is a Q_p tape with depth ≤ceil(a_h)−L+3 for h≥2, and ≤a_1−L for h=1. Hence **half the number of CRT field components** is exactly the slack threshold for saving at least two levels of denominator depth in every power. When h≡1 mod d, it is the threshold even for a saving of one level. The proof does not identify the optimum new depth at the threshold. This matches the regime of the F272 robustness mechanism on genuinely ramified field routes, though it is a separate integer-coefficient family, not the folded 0/1 cubic.

## 1. Components and their single-factor lattice

Put E=Q_p(π), π^d=p, with O=Z_p[π]. Since d | p−1, all d-th roots of unity are already in Q_p and E is a cyclic totally ramified extension. For each a∈{±c_i}, let r(a)=(1+a/p)^(1/d) be the root congruent to 1 mod p, a p-adic unit in Q_p (Hensel or the binomial series). The roots on this level are ζ π r(a) for ζ in μ_d. Their minimal polynomials x^d−p−a are Eisenstein. Thus E occurs s times at h=1, and multiplying powers over Q_p gives s^h d^(h−1) copies of E. The projection of the order lattice to any component is the full O, since each single root differs from π by a unit scalar in Q_p. Each field multiplication has exact rank 2d−1; the total rank formula follows by F262. All optimal tapes separate by F269.

For a root α, v_p(F′(α))=(s−1)L+(d−1)/d: P′ at its label a has valuation (s−1)L and g′(α)=dα^(d−1). The inverse different of the component lowers the lattice cutoff by (d−1)/d, by the monic Euler/top-coefficient duality as in F270 (minimal polynomial t^d−p). Hence every single component in the h-power has cutoff a_h. Interpolation of 2d−1 products per cubic/general degree-d field is integral since p≥2d−2, and CRT reinsertion spends at most ceil(a_h), matching the optimal lower. For slack <b_h/2, F272 and the finite floor improvement F273 apply and leave at least one good field, of depth at least floor(a_h). Nothing here presupposes separation for nonminimum tapes.

## 2. Pairing ramified components and the exact projected lattice

For h≥2 pair only the first variable at ±c_i, holding all other level values a_j fixed. Within the first-variable E branch, fix relative root choices ζ_j (j≥2) for the other coordinates, so the two components of a pair have
    x_{1,±}=π r(±c_i),     x_j=ζ_j π r(a_j) [same on both sides for j≥2].
These pair groups partition the b_h components. Let q_i(x)=g(x)²−c_i², and Q_i=Z_p[x_1]/q_i, a free rank-2d monogenic suborder of the pair E×E. Denote x_±=x_{1,±}, δ=x_-−x_+. A unit scalar multiple of x_2 gives the **diagonal** π in the projected order (there is at least one singleton variable because h≥2). Other variables besides x_1 are diagonal O. Therefore the exact projection of the original power order lattice onto this pair is
    P_i=O[x_1] = { (a,b)∈O² : b−a∈δ O }.
Necessity follows because polynomials in x have differences divisible by x_-−x_+. Conversely take a linear polynomial over O with values a,b to see sufficiency. We have v_p(δ)=L−1+1/d=L−(d−1)/d: for L≥2 the first term of r(-c)−r(c) has valuation L−1 and nonzero unit coefficient, and higher orders have greater valuation as d is a unit.

Importantly P_i⊂p^(−1) Q_i, **uniform in h**. Use its O-basis (1,1),(0,δ) and expand O in powers π^j, 0≤j<d. The diagonal π^j has values x_±^j r(±c)^(−j), so it equals x_1^j(A+B g(x_1)) in the pair, where A is the mean and B the difference over 2c of those two scalar units. A is integral; B has valuation ≥−1 because their difference is divisible by p^(L−1). For (0,δπ^j), write
    x_1^(j+1) · [(r(-c)−r(c)) r(-c)^(−j−1)] · (1−g(x_1)/c_i)/2.
Its coefficients likewise have valuation ≥−1. These exact pair identities prove the lattice containment. Input projection from the original lattice therefore costs at most one pole per input when the computation is in the monogenic Q_i basis. A separate CRT split of x_1 into the two field values would lose the entire improvement.

## 3. Exact reinsertion cap for the monogenic pair order

Write η=(d−1)/d. The complementary polynomial H_i=F/q_i is a polynomial in g(x)², hence constant on the pair, with valuation (s−2)L. Set
    κ = H_i(x_+) ∏_{j=2}^h F′(x_j)
in E; it is the same at either side by the matched-root convention, and v_p κ=a_h−L. The denominator for the single component ± in the original power top-coefficient trace functional is
    D_± = κ q_i′(x_±) = κ (±2 c_i) d x_±^(d−1),
with valuation a_h+η. To insert a candidate pair vector y=(y_+,y_-) into the global tensor-power order lattice, its top pairing against all original lattice vectors must be integral (perfect monic top duality, same as F270); only the projection P_i matters. The O-module basis of P_i in §2 means the exact tests are
    Tr[(y_+/D_+ + y_-/D_-) · O] ⊂ Z_p,
    Tr[(y_- δ / D_-) · O] ⊂ Z_p.
The inverse different condition for each scalar inside Tr is v_p≥−η.

For the Q_i monomial y=(x_+^j,x_-^j), 0≤j<2d, the scalar in the first condition is
    (x_+^(j−d+1)−x_-^(j−d+1))/(2c_i d κ).
For any integer exponent a its numerator has valuation ≥v_p δ+(a−1)/d by difference-of-powers, including negative a (divide by the relevant powers of x_± of valuation 1/d). For j=0 this valuation bound is exact because a=1−d is a nonzero p-adic unit and x_+/x_-≡1. Consequently a common reinsertion scale p^M for these Q_i basis outputs must and need only satisfy
    M ≥ ceil(a_h)−L+1
for this first trace condition. The second needs only M ≥ ceil(a_h−L+η) because x_-^j is integral, so adds no stronger requirement. Thus reinserting Q_i into the original lattice costs exactly ceil(a_h)−L+1 in the worst basis value; this does not suffer an extra pole from replacing the trace-dual lattice by a coarse containment.

## 4. Upper tape at the threshold and formal scope

The monogenic order Q_i has an integral Toom tape of length 4d−1, evaluating at 4d−2 distinct finite residue representatives plus ∞ (possible p≥4d−2), then reducing by q_i. Use it on each projected pair, with both input maps allowed one pole from §2 and output map as in §3. Hence worst total term depth is at most ceil(a_h)−L+3. There are b_h/2 pair groups, yielding cost (4d−1)b_h/2=(2d−1)b_h+b_h/2. For h=1 the original projection onto Q_i is integral, and H_i constant directly gives the better cap a_1−L without using the singleton-generator argument. At t<b_h/2 the lower floor(a_h) is within one of the exact optimal-depth ceil(a_h), so saving ≥2 is impossible. At the threshold the paired upper saves ≥L−3≥2. If a_h is integral (h≡1 mod d), the prethreshold lower equals the previous optimum exactly. All coefficient calculations are over Q_p; separating the roots via unit lifts is not a proof of rational descent when h≥2.

## Replay

python3 f277-replay/check_tame_pair_lattice.py tests 28 projection generators and 1,944 trace-basis pairs in degree 2–5 examples, using Hensel lifts for r(±c) and exact trace valuation in the tame π basis. It verifies both the upper reinsertion scale and failure at one smaller exponent, not merely the final inequality. Example p=13,d=3,s=8,L=7,h=4: before the threshold the necessary depth is 198; at exactly b_h/2 extra products a tape has depth at most 194. This addresses sharpness for a class of ramified products, not a discovery about full matrix multiplication or publication.
