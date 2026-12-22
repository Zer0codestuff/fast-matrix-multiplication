# F234 — C909 §3 and C910 §3: affine lift, literal bank, and projected-fibre count

**Positive** for the two requested geometry/bank sections. This audit assumes the directions and additive map provided by their preceding sections; it does not re-audit Riemann–Roch, constants, Kloosterman estimates, width rates, or priority.

## C909: full quotient type, char-two label field and unrelated data ring

The K-linearity of f(a)=−bar(a) shows that the slope coset's abscissa x_i has the same type t, so every (a,x) occurs in exactly one quotient diagonal slot. Left and right coordinate families are injective in v_i since s and f(s) are nonzero. With b_i=β−s x₀ v_i one gets, for every fixed diagonal quotient pair, a bijective translation β↦b_i and then y_i=a_i x_i+b_i is forced. Thus every incidence y=ax+b is assigned once, not once per overlapping correction pair.

For j≠i, writing λ=v_j−v_i, the crossing type is t+f(s)λ. The intercept difference cancels precisely its x₀ term:
    (a_j−a_i)x_j+(b_j−b_i)=sλ(x₀+f(s)v_j)−s x₀λ=s f(s)λ v_j=−λ v_j.
No division by two, no variable that depends on the data coefficients, and no exponent or slope term missing. For given full type and offset, choose Q² line parameters; there is one x and then one y. This is the exact size of the full pool, independent of how often a crossing actually uses its members. Offset zero is possible (take v_j=0) and does not invalidate either the partition or the bank.

C892's corrections are raw ordered lane products at the two **literal physical** endpoints, with the coefficient in the decoding dictated by that matching. No global outputs enter the bank. Distinct lane/index/sign roles in the tape are already separate after collecting coefficients, so a coordinate pair used elsewhere as a desired incidence cannot introduce an extra diagonal error or be mistaken for an output to subtract. Computing a bank gate only once globally does not mean suppressing any decoding application. Declaring a cross term to be free merely because it lies on the global mask would be wrong.

## C910: projected quotient and inverse graph

The map T:K²→M, T(a,x)=π(x)−π(a), is surjective because π is. Its affine fibre at each t is therefore of size Q²/|M|. For the given direction, equal π(sv) and π(s⁻¹v) put H_t in ker T, not merely in a subset of some selected good pairs. H_t is a linear subspace of size k by injection of v↦sv. Consequently cosets of the whole H_t partition every full fibre even if t forgets most of the original labels and each type has a different direction. The two physical label coordinates within each coset are separately injective. For each quotient pair β again gives exactly one of each intercept b and the matched point's ordinate y; no overlap between fibres or cosets is possible because each output remembers (a,x).

For j≠i, projected type is t+π(s⁻¹λ) by replacing x_i with x_j, and the same affine intercept cancellation gives offset λ v_j (since ss⁻¹=1). This check works in odd as well as binary label characteristic. Fixing an arbitrary type t' and offset d', choose (a,b) in Q² ways; π(x)=t'+π(a) has exactly Q/|M| solutions; then y=ax+b+d' is uniquely specified. These are precisely **Q³/|M|** distinct physical pairs. Since type and offset are functions of the physical pair, different (type,offset) enumeration bins are disjoint, even if a bank member is also a target. The outer bound is therefore at most |S||D|Q³/|M| physical pairs (maybe not all used). Multiplying by w² for independent ordered lane products gives the claimed cost. The C909 value Q² cannot be reused without the extra quotient multiplicity Q/|M|.

## Independent finite replay

`audit-C909-C910/replay_affine_and_inverse_fibres.py`:

* Q16 norm-one fixture: all 4,096 incidences exactly once, 256 full physical pairs for each type/offset, 3,072 oriented on-mask crossing applications. M₂(Z) multilane replay: 40,960 bank uses from 29,136 literal keys, exact outputs. Deliberately omitting on-mask bank terms fails at 3,070 outputs, reversing the bank multiplication order fails all 4,096.
* Q8 inverse/projected fixture (odd binary extension degree): all 512 incidences exactly once, 256 physical pairs per type/offset (Q³/2), 384 oriented on-mask uses. Exact width-three M₂(Z) data replay uses 3,776 literal bank keys from 5,120 corrections; reverse-bank or on-mask omission fails as expected.
* Q9 odd-prime-label geometry fixture: all 729 incidences, exact 243 physical pairs per bin (Q³/3), and 486 oriented on-mask crossings. No lane-width/rate claim from this geometry-only control.

The finite selectors only verify geometry, identity and counts; they are not proofs that the bank is asymptotically small. No publication.
