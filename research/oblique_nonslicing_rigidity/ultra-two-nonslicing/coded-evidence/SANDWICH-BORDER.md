# Fixed-shape separation: exact sandwiches, border sandwiches, and row decoders

Let a,b,c,s,r be any positive integers. Decompose U=E12⊕E13⊕E23 with sector
sizes a,b,c, take dim V=s, dim W=2r. Consider exactly three ordinary calls
of shapes (a+b,s,r), (a+c,s,r), (b+c,s,r), in those fixed physical index
orientations. Their product volumes sum to the target volume. This theorem
concerns restrictions on the maps used to combine the three calls, not the
unrestricted tensor rank of any of the four matrix-product tensors.

1. With an arbitrary rectangular **sandwich** on each of the three inputs
   in trace form for each call, no exact representation exists, over any field.
2. Over Q there is an explicit one-parameter family of such sandwiches whose
   sum is the target plus a term of degree one in the parameter.
3. If the output map need not be a single sandwich per call, the same three
   subcalls give an **exact** algorithm, by the elementary [3,2] decoder in
   the README, over any associative ring supporting the component calls.

**Impossibility.** Reshuffle the target to I on U⊗V⊗W as in the parent
README. Every term is X_i⊗Y_i⊗Z_i, with factor ranks at most the three
billed sizes. Volumes sum to the full ambient dimension. If the terms sum
to the identity, they must all attain their maximum rank, with complementary
images. They are the corresponding projections: on the image of term j,
term j is the identity and the two others vanish. In particular Y_i has full
rank. The U images of each pair intersect in positive dimension, since
each sum of pair sizes exceeds dim U. The W images of that pair must
therefore be disjoint; since both have dimension r, they span W. For i≠j
choose a nonzero u in im X_i∩im X_j. Term i being the identity on its own
image implies X_i u≠0; Y_i is invertible. Term i vanishes on the *whole*
image of j, so Z_i must kill im Z_j. The other two W images together span W,
forcing Z_i=0, a contradiction. This proof allows arbitrary oblique bases,
not just coordinate subsets or signed sums.

**Degeneration.** Choose pairwise distinct c1,c2,c3 (e.g. −1,0,1 over Q).
In the sector E_ij put P_i=(c_i−c_j)⁻¹I and P_j=−P_i, setting the third
P to zero there. Across sectors these diagonal matrices have exactly the
required U ranks and satisfy ΣP_i=0 and Σ c_i P_i=I_U. Define the W map

    F_i(t) = [ I ; c_i t I ] [ c_i t I , I ]
           = [[c_i t I, I],[c_i²t² I, c_i t I]],

with r×r blocks. Its rank is r. The sum t⁻¹ Σ P_i⊗I_V⊗F_i(t) is exactly
I_U⊗I_V⊗I_W + t·(Σc_i²P_i)⊗I_V⊗E21, where E21 has a single identity
block below the diagonal. Thus the pole cancels, the constant term is the
target, and the error has degree at most one. `sandwich_border.py` replays
the Laurent coefficients from the two rectangular factors, not the
expanded F_i. The field only needs three distinct scalars for this part;
characteristic zero suffices for the stated rational example.

This also clarifies why an invertible reshuffle alone is insufficient to
establish exact multiplication. For nonzero t the error matrix is square-
zero, so this family is invertible, yet exact identity is impossible with
the same three sandwich calls. An unrestricted row-dependent output decoder
can invert the correction and make the result exact; direct parity decoding
needs neither t nor division. No historical priority claim is made.
