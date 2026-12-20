# Finding whether any reduction is reachable is PSPACE-complete

Given one explicit correct square matrix multiplication scheme, decide whether its constant-count two-product flip component contains any scheme with a reduction. This is PSPACE-complete over every fixed finite field, and remains so for fixed-coordinate strict ternary integer schemes if every intermediate coefficient must be in {-1,0,1}. A yes route uses ordinary two-product shears, then just one two-to-one merge. The negative proof excludes every reduction in the sense of [Kauers–Moosbauer Definition 2](https://arxiv.org/abs/2212.01175), including their reductions involving more than two terms that share one factor ray. Thus it addresses their Question 5 about reductions reachable by fixed-level flips. It also excludes arbitrary exact two-to-one decreases before the condition is reached. It does not concern arbitrary many-product refactoring or count-increasing steps.

## Add a conditional probe to the anchored NCL tensor

Use configuration-to-edge AND/OR NCL ([Hearn–Demaine Theorem 5 and Theorem 12](https://erikdemaine.org/papers/NCL_TCS/paper.pdf)). Choose the incidence k of designated edge e that is outward initially. We ask whether it can become inward. Use the same sparse mask core as `TWO-FLIP-PSPACE.md`. Add two latent identity indices J,J', two outer A rows a,p, and an outer B column b. Add these entries (everything not listed remains zero, or is as specified in the unextended core):

    X[a,k]=1, X[a,J]=−1,
    X[p,J]=s, X[p,J']=s',
    Y[J,d_e]=u', Y[J,b]=Y[J',b]=1.

The three quantities s,s',u' are free sleeve coordinates with unit-star masks. Specify tail entries XY[a,d_e]=0, XY[p,b]=XY[p,d_e]=0. Tail entries at a in the old test columns are the fixed test coefficients of incidence k; XY[a,b]=−1, and all other new tails are zero. Hence u'=u_k, s'=-s, and s u'=0. There are no tail stars. The extended core is minimal at R+tau as before; every canonical solution of the old NCL problem extends by s=s'=0 and u'=u_k.

The Y matrix still varies in independent columns on disjoint incidence blocks (one extra entry in column d_e), so the readback lemma is unchanged. Before first interaction with the external null circuit, a core path can only travel in the original NCL component. Over a nonbinary field use the neutral-edge readback in `ALL-FIELDS.md`; observing u'=0 forces the desired orientation, not a neutral edge.

## Two conditional factor rays

Let A*=e_J−a+p and B*=e_J+b. If any product of a minimum core list has A factor proportional to A*, it must have nonzero anchor compression: otherwise its B factor lies only in the outer B coordinates, and its dyad has a nonzero tail because A* has nonzero outer components. But every zero-anchor dyad in a minimum list belongs to the sleeve-only mask space. Hence that term may be chosen as a projector representative in a rank-R completion. Its projected A factor is the J anchor ray, and its outer p coefficient forces s=1, therefore u'=0.

If a minimum list has a factor proportional to B*, the same argument applies with A and B interchanged. Its J anchor row has the prescribed b coefficient and no d_e coefficient, forcing u'=0 in its chosen completion. This proves that either trigger ray anywhere in the core is sufficient to read a legal configuration with the desired reversal. The argument does not assume the core remains in its canonical basis.

Conversely at a canonical completion with u'=0, activating s=1,s'=−1 gives at index J the literal active product A* tensor B* tensor e_0.

## Lift the source moves without using the external circuit

While s=s'=0, all witness and edge changes away from the target use the previous two-product identities. An old incidence k appearing in a witness shear carries the additional fixed a entry; the other incidences involved in that vertex do not, so witness sums remain ternary.

To flip the designated edge, first choose the two endpoint witnesses zero on it, as before. Let l be its other incidence. The active factors now satisfy A_k−A_l+A_J=e_k−e_l+e_J: the a_e terms cancel between k,l, and the a terms cancel between k,J. Expose that combination in the active bank by sequential target-k shears with signs −1 at l and +1 at J; do the identical first-factor basis shears on the three outward masks, which all share d_e. The paired active B factors at l,J become B_l+B_k and B_J−B_k; the d_e entries are respectively 1 and 0, and the other outer test columns remain ternary. The exposed active product and mask share exactly the A combination. Transfer delta d_e from the mask into its active partner while subtracting delta e_0 in the mask decoder; undo the four basis shears. This updates u_k,u_l,u' by delta,−delta,delta and is ternary at each step. The decoder sums have the same invariants u_k+u_l=1 and u'−u_k=0.

At a reached target orientation u'=0, activate s by the symmetric two-pair procedure: B_J−B_J'=e_J−e_J'. Expose this shared B in the active pair and the two p-sleeve masks, transfer p into the active A and subtract e_0 in the mask decoder, and undo the two basis shears. This is five elementary moves. Intermediate sums are ternary because s+s'=0, and the two anchor indices differ. It produces the stated literal trigger product.

## Add an inert zero circuit that reduces only when triggered

Choose injective maps phi_A,phi_B,phi_C from a four-dimensional Boolean feature bank: its first coordinate vector maps to A* in A, B* in B, and an external basis vector in C. The other three in A and B map to fresh exterior coordinates; all four in C map to independent exterior coordinates. Sum the 15 nonzero feature-node products with signs (-1)^|x| in one factor. This is exactly zero over Z and every field, by the degree-three alternating-sum identity; the omitted zero-node product is zero. The factors are ternary. In each mode the 15 nonzero factors have distinct projective rays. The only A and B rays in the core are A* and B*, respectively; there is no C ray in the core. Put the signs in C so the distinguished circuit product has A*,B* literally.

Use the ordinary residual stencil from the main theorem, now placing its repeated features in complements of the spaces spanned jointly by the core and the circuit. It exactly embeds the unchanged payload plus the zero circuit in an ordinary square product. No residual term can participate in a flip with those terms or each other. Until a core list exposes one of the conditional rays, there is no common factor in any guard/core pair or circuit pair. Any exact two-to-two refactor of such a pair is trivial by rank-two uniqueness. A core/coefficient state in this period is therefore still a minimum core list with all noncore terms fixed. It cannot admit any reduction: reductions entirely inside the core contradict its proved minimum rank; any other reduction in the usual sense would require a shared factor ray; any arbitrary two-to-one is also excluded by rank two. If the input NCL instance is negative, the core cannot expose either trigger ray by the readback argument, so the component never reaches a reduction.

If NCL is positive, lift its edge path and activate the probe. Merge the active J product with the distinguished null-circuit product by their common A*,B*. The two C factors sum to a nonzero ternary factor since one is the zeroth core unit and the other is external. Exactly one product disappears. This proves completeness and makes the negative result precise despite overall nonminimality of the starting ordinary formulas.

As before, finite coefficients and fixed starting count give polynomial space for traversing the component, and a reduction of the published kind can be recognized by grouping same-factor terms and testing rank, or by nondeterministically guessing the subset. Ternary integer soundness follows by reduction mod two; a zero product can be deleted, which is already impossible before trigger. The property of admitting a reduction is invariant under ordinary bilinear symmetries; every orbit path lifts to a fixed-coordinate path from the given start, so no additional symmetry guards are required in this one-endpoint problem.
