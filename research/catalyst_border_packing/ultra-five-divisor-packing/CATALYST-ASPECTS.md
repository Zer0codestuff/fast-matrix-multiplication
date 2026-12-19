# Border catalyst replacement across several rectangular aspects

For a packet `MM(a,b,c)`, its aspect is b/c. Give it weight a c. Consider two arbitrary direct sums S,T of such packets. Assume their **weighted aspect measures** agree:

    sum_(i : b_i/c_i=r) a_i c_i = sum_(j : v_j/w_j=r) u_j w_j   for every r.

There may be several distinct aspects on both sides. This condition includes saturation of both outside dimensions. If an arbitrary nonzero tensor C enables the border restriction `S⊗C → T⊗C`, then an explicit direct sum of ordinary rectangular matrix-product tensors enables that conversion **exactly over the base field**. It has the same two outside dimensions as the concise core of C. No lower bound is claimed on its third dimension.

The [previous single-aspect proof](CATALYST-COMPLETE.md) used only one canonical slope piece. This theorem uses **every slope grade at once**. A grade can mix different base aspects and different internal catalyst slopes, so separate single-aspect applications do not suffice. The proof uses the same standard noncommutative rank theorem to guarantee nonsingular block blow-ups of balanced pieces.

## The full canonical flag

Use the least and greatest maximizing pairs of `λ dim X−dim Y` for the catalyst's matrix space, as in [CATALYST-COMPLETE.md](CATALYST-COMPLETE.md). For θ<λ, **every** maximizer P at θ lies inside every maximizer Q at λ. Indeed, compare P to their meet at θ, and compare Q to their join at λ. By dimension modularity the differences have the form

    θ Δ_X − Δ_Y ≥ 0,       λ Δ_X − Δ_Y ≤ 0,

where both Δ denote nonnegative dimension increases from the meet to P (equivalently from Q to the join). Thus both increases vanish and P lies inside Q.

Away from finitely many slopes there is a unique maximizing pair: all active affine functions on the upper envelope then have the same slope and intercept, so all maximizing pairs have the same dimensions, and closure under joins forces equality. At each breakpoint, the least and greatest are the adjacent flags. They are the unique optimum from immediately below and immediately above; at the breakpoint the extremal dimensions distinguish them, with the least having the smallest domain dimension. Starting at the empty pair and ending at the full pair, the nonzero quotients form the full flag. Write its quotient tensors as `C_h:U_h→V_h`, with dimensions u_h,v_h and balanced slope `λ_h=v_h/u_h`. These dimensions sum to those of the concise C on each side.

## What survives a border limit

In `MM(a,b,c)⊗C`, the maximum value at slope t is `a c F_C(t b/c)`, where F_C is the catalyst profile. The endpoint flags factor by multiplicity and block-coordinate symmetries; the argument for the square case applies equally with independent b- and c-axis actions. Thus quotient h occurs in this packet at the combined slope `t=λ_h c/b`, with left and right dimensions `a b u_h` and `a c v_h`.

The two weighted aspect measures agree, so the complete profiles of S⊗C and T⊗C agree. Their canonical endpoint dimensions agree as well: the one-sided slopes of their profile give the domain dimensions of the two extremal flags, and their range dimensions follow from the shared objective value. Transport the **full-source** flags along the generic exact restriction. In the limit each transported pair is admissible, maximizing, and has the dimensions of its corresponding target extremum. It must equal that extremum. Hence the induced border restriction survives on every individual combined slope grade t. Its source is the direct sum of all `MM(a_i,b_i,c_i)⊗C_h` with that grade t; its target is the analogous sum, and both outside dimensions agree.

## Extract the same ordinary catalyst in all grades

For each h independently, choose positive amplification integers e_h,f_h so that the f_h-by-e_h matrix space of `C_h` has an invertible square slice. This is possible by the balanced dimension inequality and the [no-shrunk-space theorem](CATALYST-COMPLETE.md). Fix an invertible reference and let A_h be its normalized generated algebra. Write `Mat_(s_hk)` for the simple factors of its semisimple quotient and `d_hk` for their primitive represented ranks. The two block actions imply e_h and f_h both divide each s_hk.

For a fixed grade t choose a **common** rectangular amplification pair E,F with E/F=t. Increase both by a common multiple until

    m_ih = E b_i/e_h = F c_i/f_h

is an integer for each term in that grade, on both sides. The equality follows from the grade relation. The combined normalized algebra for this packet is `Mat_(m_ih)(A_h)`, represented a_i times: choose a block diagonal amplification of the fixed reference and permute the two block coordinates. More explicitly, full block expansion of a space W with invertible Z, followed by normalization at `I_m⊗Z`, generates `Mat_m(alg(Z^(-1)W))`. The normalized algebra is independent of invertible reference: the ratio of two references and its inverse both lie in the same unital generated algebra.

Apply [the word-algebra lift](CATALYST-WORDS.md) to this amplified grade. It produces integral width equations on the simple factor sizes `m_ih s_hk`, with column multiplicities `a_i d_hk` (and the analogous target values). On every source row, divide the width equation first by E and then by F. These are precisely the two width equations for the packets in the grade with ordinary catalyst factors

    D_hk = MM(d_hk, s_hk/e_h, s_hk/f_h).

The column equations already have the correct outer multiplicities. Assemble these transports across all grades without mixing their labels. This yields an exact integral transport for S⊗D to T⊗D, where D is the direct sum of **one** copy of each D_hk. By construction D has exactly the outside dimensions of C. The coordinate block construction needs no scalar extension. ∎

## Where the equal-measure hypothesis matters

It forces the transported flags to land on both canonical target endpoints simultaneously. If S and T have different weighted aspect measures, the generic and special objectives can be strictly unequal. A transported source flag then need not be any canonical target flag, and this proof makes no general replacement claim there.

Replay: `python3 -B catalyst_aspects.py | cmp - catalyst_aspects.json`. The independent checks enumerate a catalyst with two different nonzero slope layers, verify a grade involving both base aspects and both catalyst layers over four finite fields, and check mixed grade amplification factors and normalized word algebras. The argument, not the finite replay, proves the border statement.
