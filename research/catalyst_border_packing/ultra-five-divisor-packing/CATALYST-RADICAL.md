# Radical-budget lower bounds for arbitrary border catalysts

Consider ordinary matrix-product sums. Suppose the two outside dimensions match, so the outside maps along a generic exact restriction are invertible. This note gives a quantitative obstruction for **arbitrary** border catalysts, with no aspect-equality, invertible-slice, or semisimplicity assumption on the catalyst.

The headline family is

    S_n = six independent MM(n,n,n),
    T_n = MM(n−1,n,n) ⊕ MM(n+1,n,n)
        ⊕ MM(n,n−1,n) ⊕ MM(n,n+1,n)
        ⊕ MM(n,n,n−1) ⊕ MM(n,n,n+1),      n≥2.

All three variable dimensions on both sides are 6n². Every convex aspect test passes already without a catalyst, and every nontrivial moment inequality is strict in all three orientations. Nevertheless, **any arbitrary border catalyst for this conversion must have each of its three concise dimensions at least n+1**. More strongly, its two-mode commutant in every orientation must have dimension at least n². A catalyst given by the trace tensor of a finite-dimensional commutative Frobenius algebra must therefore have dimension at least n² in each mode. We do not prove existence of a catalyst of any size for this family.

The same argument excludes every catalyst with any concise dimension below 4 for one MM(4,4,4) versus the three cyclic packets of shape (2,2,3). Thus the 2×2×2 W tensor cannot activate that conversion, even with arbitrary linear maps and limits.

## A bounded loss of semisimple information

Work over an algebraic closure, and let E be the pair commutant of the catalyst C in the two chosen outside modes. Its faithful actions on these modes follow from concision: a pair acting as zero on one side also acts as zero on the other because the slice images span and their common kernel is zero. Write the semisimple quotient as the product of `Mat_(r_h)`, with two positive primitive-idempotent ranks e_h,f_h. Primitive ranks may be read in any matrix-unit complement, since filtering the representation by radical powers gives the same answer for all lifts. Each rank is positive by faithfulness.

For a packet `MM(a,b,c)⊗C` its commutant is `Mat_a(E)`, with primitive ranks `b e_h,c f_h` in the corresponding simple factor. This is the [pairwise matrix-unit identity](CATALYST-COMMUTANT.md): test each independent b-by-c unit and each C arrow. For a direct sum of packets, take products. Denote the source row counts by a_i and target row counts by u_j.

Over the fraction field of a border trait, the full source commutant, not necessarily the whole commutant of the chosen restricted tuple, transfers by the two invertible outside maps into the generic restricted tuple's commutant. Intersect this transferred algebra with the finite free ambient endomorphism lattice over the trait. The intersection is a finite free **saturated** lattice of the same rank as the full source algebra; its reduction is injective into the ambient endomorphisms. It is an algebra, contains the identity, and its limit A₀ lies inside the target commutant B, since commuting with all arrows is a closed equation. Thus

    dim A₀ = (sum_i a_i²) dim E,
    dim B  = (sum_j u_j²) dim E.

In particular the sum of squared multiplicities cannot decrease under any catalyst. Put `δ = (sum u_j²−sum a_i²) dim E`. Project A₀ to P inside the product of target simple blocks `Mat_(N_jh)`, with `N_jh=u_j r_h`. This loses at most the dimension of the target radical, so the codimension of P in that product is at most δ.

### Defect from composition-factor slots

For each standard target representation of dimension N_jh, choose a composition series as a P-module. A slot in a series has dimension ℓ_q if its type is the q-th simple factor of `P/rad P`. Let t_q be the total number of slots of that type across all target standard representations. These representations together are faithful, so each t_q≥1. The upper triangular flags and the shared semisimple diagonal give

    codim P ≥ (1/2) sum_(j,h) [N_jh² − sum_(slots in j,h) ℓ_q²]
               + sum_q (t_q−1) ℓ_q².                         (1)

Indeed the maximum strict-block-upper size is half the difference of the squares; the diagonal image has dimension only `sum_q ℓ_q²`, even when the same simple action appears in several slots.

A type with t_q=1 is **private** to one slot in one target block. If a set of target blocks has no private types, then (1) implies

    codim P ≥ (1/2) sum_(those blocks) N_jh².                (2)

For any repeated type, t_q−1 is at least half the number of its occurrences in the selected blocks, so its duplicate cost cancels their slot-square terms.

### Primitive ranks survive in the source

The projection A₀→P has nilpotent kernel, so its semisimple quotient equals that of P. Lift a matrix-unit complement through the complete trait lattice by diagonal idempotent and off-diagonal corner correction, as in [the word-algebra lifting proof](CATALYST-WORDS.md). Reduction is onto A₀, and its kernel tends to zero under multiplication. The lifts give a unital semisimple algebra inside the generic source companion algebra. Projecting it to the source quotient stays injective; a semisimple ideal cannot lie in the nilpotent radical. On each outside space represented ranks of primitive idempotents do not change: over the trait the images are free direct summands, and after passing through a radical the ranks are sums of the ranks on its induced layers.

In particular a **private** type in target block (j,h) has primitive ranks exactly `v_j e_h,w_j f_h`. In the source the same ranks must be nonnegative integer combinations of the two rank pairs `(b_i e_k,c_i f_k)`, with the **same coefficients** in both coordinates. This yields concrete arithmetic obstructions to privacy, even though A₀ itself may have a radical. The argument does not assume the perturbation preserves semisimplicity.

## Apply the budget to the six-packet family

Fix an orientation, a prime ℓ dividing n, and let d_e be the smallest ℓ-adic valuation of the positive ranks e_h. For any label h of this minimum valuation, the two target packets with second vertex n±1 (outer multiplicity n) cannot have a private type at block (j,h). A private first rank would have valuation exactly d_e. But each source contribution is `n e_k`, divisible by `ℓ^(val_ℓ(n)+d_e)`. The other outside coordinate analogously blocks privacy in both packets with third vertex n±1 for labels minimizing the valuations of f_h. These four packet groups are disjoint. Since each r_h≥1, (2) costs at least half of four blocks of size n, namely 2n².

The difference in squared multiplicities is exactly 2, so the budget inequality forces `dim E≥n²`. Because E embeds faithfully into each outside endomorphism algebra, each outside dimension is at least n. Equality for either dimension would identify E with the full matrix algebra of that dimension and make it semisimple. In that case the [semisimple-commutant formal slice](CATALYST-COMMUTANT.md) extracts an exact ordinary catalyst. Since all three dimensions are saturated after tensoring, exact transport would force identical packet multisets after cancelling the catalyst, as in [the earlier converse](CATALYST-SPECTRUM.md). This is impossible for S_n,T_n. Hence both outside dimensions are at least n+1. Rotate modes to get the third.

For a commutative Frobenius algebra, identify the slice reference with the identity using its nondegenerate pairing. The commutant is the regular algebra acting by multiplication: any endomorphism commuting with every multiplication is determined by its image of 1. Its dimension equals that of the algebra. Thus a catalyst of this form has dimension at least n².

For comparison, the base source in each orientation is a measure concentrated at aspect 1. The target has the same mass and mean and is genuinely spread. Strict Jensen gives every strict convex moment test in the correct direction. The obstruction is invisible not only to one profile check but to the entire catalytic aspect spectrum.

## The small cyclic example

For source MM(4,4,4) and target the cyclic orbit of (2,2,3), the squared multiplicity gap is 1 in every orientation. Choose ℓ=2. Both possible target outside widths 2 and 3 have smaller valuation than the source width 4. Thus for every catalyst label minimizing the valuation of e_h, **all three** target blocks lack private types. Formula (2) gives codimension at least `(2²+2²+3²)/2=8.5`, hence at least 9. Therefore `dim E≥9`. An outside dimension 3 would again make E a full semisimple matrix algebra, which would force ordinary exact catalysis and packet equality under the full dimension saturation. Thus every concise catalyst mode has dimension at least 4.

## Reproducibility

Run `python3 -B catalyst_radical.py | cmp - catalyst_radical.json` and `shasum -a 256 -c CATALYST-RADICAL.sha256`. The finite checks independently enumerate 17,576 slot configurations for (1)–(2), replay the dimension/profile arithmetic for sizes 2 through 300, and check the valuation obstructions. These are verifications of the estimates, not evidence that an unexcluded catalyst exists. All proofs concern fixed matrix-product tensors, not scalar tensor rank, implementation speed, or an asymptotic-exponent result.
