# A polynomial arithmetic gap in exact shared-leg separation

This is an exact ordinary bilinear matrix-product wrapper result, in the common-first-leg model of [the separator](../jet-separator/README.md), not an unrestricted matrix multiplication rank or exponent. The open question here is whether exact copy redundancy can depend substantially on the coefficient ring even when all shapes and ranks are otherwise fixed. The answer is yes.

Let M be the number of independent target sectors, L the number of source copies, and r=L−M. For a uniform dot width n=3 or 4 let

    r₃(M) = min{r : binom(r,3) ≥ M}.

- Over Z[1/2], for widths at most four, **L=M+r₃(M)** suffices. Over Z the very same number of copies gives **exactly twice** the target using only integer coefficients, so a single exact division by two per output coordinate suffices. No other division is needed. The coefficient expansion preserves multiplication order over an arbitrary associative unital ring.
- For uniform n=3 or 4 the best construction below is **within one copy of optimal** over Z[1/2] and every characteristic-three field. The lower is M≤binom(r+2,3)−r at width three and M≤binom(r+1,3)−(r−1) at width four. The sharp leading excess is (6M)^(1/3).
- In contrast the exact characteristic-two and native integral lower bounds of [exact-carriers](../exact-carriers/README.md) require r~sqrt(2M) for n=3 and n=4. The same square-root lower also holds over every field if the common carrier is required to include the literal pure target coordinates.
- For **every** fixed width n≥3 over **every** odd-characteristic field and over Q, there are exact wrappers with excess o(sqrt M). With q the least power of two ≥n, the explicit general excess is O_n(M^((q/2−1)/(q−1))). We do not claim a uniform half-only denominator for q≥8, nor the corresponding characteristic-zero optimum.

For example, at M=1,000 and uniform width four, the exact native integral minimum is 1,047. The new dyadic wrapper uses 1,020 copies with one exact halving, and the same count is native over all odd-characteristic fields. The comparison is between precise wrapper budgets, not stand-alone 1,000×1,000 matrix products.

## 1. Four exact channels from three Walsh coordinates

For Boolean points with signs p_0=1 and p_1,...,p_(r−1) ∈ {−1,+1}, let H be the evaluation rows of the r degree-one signed characters p_i (including p_0). Each target h uses a distinct three-subset S={a,b,c} of {0,...,r−1} and character χ_h=p_a p_b p_c.

Fix the two signs s,t∈{−1,+1}. For every point,

    4 χ_h · 1[p_b p_a=s and p_c p_a=t]
      = χ_h + s p_c + t p_b + st p_a.

The four channels have disjoint support and each has coefficient χ_h modulo H. This is an exact ordinary rank-one slot allocation, not an interpolation limit or a claim that the four input values are correlated.

To choose **exactly M+r points** with native dyadic decoding, interpret every p_j with j>0 as 1−2b_j. A cubic signed character containing 0 is an ordinary degree-two Walsh monomial; the rest have degree three. Include all degree-zero and degree-one monomials, then take M more in order of degree (all degree twos before degree threes). The resulting sets D form a subset downset, with L=r+M members. Use the points b=1_T for T∈D. The 0–1 Boolean monomial evaluation matrix is the incidence matrix of subset containment and is unimodular in containment order. The Walsh change of basis is triangular, with diagonal (−2)^|A| for A∈D, hence its inverse denominators divide 8.

Let F be the L×M encoding map defined by requiring that the character-evaluation rows send F to zero for H and to the appropriate unit row for each χ_h. Each channel uses a single copy at a given Boolean point (if its signs match) with right/output coefficient χ_h at that point. With first maps 4F the indicator identity therefore gives x_h on each channel. Only a denominator of 2 remains in 4F. Equivalently, 8F is integral and gives exactly 2x_h on each channel, including with ordered noncommuting blocks. Channels may be dropped independently for smaller target widths.

The sparse coefficient constructor avoids dense inversion. For target monomial index S, its Boolean moments at A are zero unless S⊆A, and equal (−1)^|S|·2^(−|A|) otherwise (Möbius inversion of the Walsh change). Inverting subset incidence a second time gives

    (8F)[T,S] = Σ_(A∈D containing T∪S) (−1)^(|A|−|T|+|S|) 2^(3−|A|).

Enumeration is by supersets A of weight at most three, so the exact integer map has O(L) sparse construction updates and nonzero slots for this bounded-width prototype.

## 2. More widths: character shifts by a simplex

For q=2^k choose m so that binom(m,q−1)≥M. Let H consist of all Walsh characters on m signs of degree at most q/2−1. For each target pick a distinct set S of q−1 coordinates, label its positions by the nonzero a∈F₂^k, and let χ_S have degree q−1. For u∈F₂^k put C_u={a:u·a=1}. If u≠0, |C_u|=q/2, so χ_S χ_{C_u} has degree q/2−1 and lies in H.

For a prescribed σ∈F₂^k sum these shifted characters with weights (−1)^(u·σ). This is q χ_S times the indicator of one of q disjoint sign patterns of the parity checks by simplex codewords; the u=0 summand is exactly χ_S. This gives q identical channels after applying the first carrier map. Restrict to the desired width.

All character rows in question are independent when evaluated on Boolean points of weight at most q−1, because the full low-degree evaluation is triangular over any field in which 2 is invertible. Select exactly dim(H)+M columns giving full row rank, then solve the finite linear system as above. The selected columns can depend on the field. Thus

    r = Σ_(j=0)^(q/2−1) binom(m,j)
      = O_n(M^((q/2−1)/(q−1))).

This is a fixed-width result as M grows. The degree and constants may grow with the specified width. It is not a claim about a fixed finite catalogue realizing all widths with the same excess.

## 3. Characteristic-three necessity, without disjointness assumptions

Use arbitrary two-sided linear encoders on the scalar fixture. Write their common L×M first matrix E and H=ker(Eᵀ), as in exact-carriers. Every slot matrix T_i has rank at most one. For a target width at least three, compress to a 3×3 corner. For this sector let d_i=(T_i)_11, B_i=T_i−d_i I₃, and τ_i=tr(T_i). Then Eᵀd=e_h, all B entries as length-L vectors belong to H, and τ∈H since tr(I₃)=0 in char 3.

For every slot, the elementary rank-one polynomial and square relation give

    det(tI₃−B) = (t+d)^3−τ(t+d)^2
               = t³−τt²+τd t+(d³−τd²),
    T²=τT.

The coefficient of t shows τd∈H^{*2}. The top-left entry of T², using B_11=0, gives d²=τd−(B²)_11∈H^{*2}. Thus τ d² lies in H^{*3}, and the constant characteristic coefficient gives d³∈H^{*3}. The diagonal cube map is Frobenius, so (E^[3])ᵀ sends d^[3] to e_h. It kills every cube of a chosen H basis vector. Consequently the number of width-at-least-three sectors is at most binom(r+2,3)−r. No assumption of disjoint read sets, perfectness, or systematic coordinates is needed.

This lower applies over Z[1/2] by actual reduction modulo 3. At width four discard one slot, kill its left vector by projecting to a 3-space in each sector, and take a right section. The remaining redundancy is r−1, so M≤binom(r+1,3)−(r−1), within one excess slot of the width-four construction. In particular at M=binom(r,3) the width-four construction is optimal over these rings. Over Q a smaller-cost solution could use denominators divisible by 3. These bounds do not exclude such maps.

## 4. Systematic carriers really are more restrictive

Suppose over any field the list of first forms includes all literal x_h up to nonzero scalars. Use one pure slot per sector as the systematic bank. Give remaining slots names j=1,...,r with parity coefficients p_ij. For a 3-wide sector h, the parity combination B_i=Σ_j p_ij T_j at target coordinate i has rank at most one if i≠h, since the associated pure slot cancels it. At i=h it is I₃ minus one rank-one matrix, hence rank at least two. A 2×2 minor of the parity pencil which is nonzero at h and zero at all others is a homogeneous polynomial in the p_ij, with no square monomials because each slot matrix has rank at most one. Evaluating these polynomials at the M parity-coefficient rows gives one independent unit direction for each 3-wide sector. Thus there are at most binom(r,2) of these sectors, **in every characteristic**.

The pair construction of exact-carriers attains this for widths 1/2/3. For uniform width four one can discard one non-pure slot and compress all sectors to width three as before, still retaining the systematic bank, so exact optimum is r=R(M)+1 in this restricted class. The signed global parity upper attains it. This proves that the cubic saving is genuinely due to changing the first encoding, not just picking better coefficients for a systematic bank.

## Prior and reproducibility scope

There is adjacent prior work on linear codes with disjoint recoveries, including [Rao–Vardy](https://arxiv.org/abs/1605.01869), [Holzbaur et al., *Lifted Reed–Solomon Codes and Lifted Multiplicity Codes*](https://arxiv.org/abs/2110.02008) and [Mergen's December 19 abstract](https://www.gokhanmergen.com/agentic-information-theory/papers/batch-codes-multiset-redundancy.html). Statements for systematic codes or characteristic two must not be used as if they were unrestricted odd-field statements. The proof here is in the ordinary matrix-product carrier model; in particular the rank-one characteristic-three argument does not assume disjoint recoveries. No cryptographic construction or hardness assessment is claimed or used.

## 5. Width-three improvement: pair and majority rows (within one copy)

At width three one can use all binom(r,2)+binom(r,3)=binom(r+1,3) independent nonlinear rows, with the same single halving. On ordinary 0/1 parity coordinates p_i, an assigned pair requests its product p_a p_b; an assigned triple requests its majority p_ap_b+p_ap_c+p_bp_c−2p_ap_bp_c. Put these three bits (append a zero for a pair) on a diagonal and subtract their majority times I₃. The result has rank at most one at *every* sample and has only one nonzero entry if it is nonzero. Its diagonal signs may be flipped so that the requested nonlinear row occurs with coefficient +1 modulo parity rows.

Choose all singleton indices, then the desired pairs and triples in degree order; take Boolean evaluation points indexed by these nonempty subsets themselves. This is downset incidence after removing the empty row and point. In the change from Boolean monomials to the selected rows, each pair has unit coefficient on its own monomial, and each triple has leading coefficient −2 on its own monomial with only earlier pair contributions. Therefore the inverse denominators divide 2 directly, and integer encoding after scaling by 2 is factorized by subset incidence. This lowers the width-three excess to min{r:binom(r+1,3)≥M}, within **one** copy of the characteristic-three/Z[1/2] lower. It is not a width-four construction.

The algebraic arithmetic comparison is strengthened for wider prototypes at the level of tensor powers. For each odd prime one can choose the simplex Fourier pivot minor nonzero at that prime; using those same indices gives a characteristic-zero chart integral at that prime. Start with one rational chart and its finite denominator support, then add a good chart for each initially bad odd prime. Integer clearing factors across these charts have greatest common divisor a power of two. At tensor depth k their k-th powers still have greatest common divisor a power of two; a Bézout linear combination therefore realizes the exact tensor-power target over Z[1/2] in at most C L^k source calls for fixed C, independent of k. This is an asymptotic tensor-power statement; the single finite q≥8 chart need not have dyadic coefficients.

## Local exact replay

```sh
set -o pipefail
shasum -c SHA256SUMS
python3 -B replay.py | cmp - replay.json
python3 -B majority_replay.py | cmp - majority-replay.json
```

The first replay checks 48,815,360 half-only dyadic coefficient positions, 9,684 ordered 2×2 block outputs over nine rings, 136,288 wider native odd-field coefficient positions, 525,344 simplex spectrum entries, and 1,200 characteristic-three rank-one characteristic coefficient identities. The second independently checks the exact majority/two-value construction at 23 sizes up to 1,024 sectors.

[CUBIC-LOCUS.md](CUBIC-LOCUS.md) gives a characteristic-free fixed-carrier rigidity complement, using an explicit cubic test for 3×3 rank one modulo the identity.
