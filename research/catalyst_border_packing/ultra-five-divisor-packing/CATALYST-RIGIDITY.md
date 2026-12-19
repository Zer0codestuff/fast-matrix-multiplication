# Two complete catalyst obstructions beyond the aspect profile

## A zero squared-multiplicity gain rules out every catalyst at full saturation

Suppose ordinary sums S,T have the same **three** variable dimensions and different multisets of matrix-product packets. Choose any one orientation. If its squared multiplicity sum does not strictly increase, there is **no arbitrary border catalyst** for the conversion.

A decrease is forbidden by the [commutant lattice dimension bound](CATALYST-RADICAL.md). If equality holds, that lattice specializes onto the entire target pair commutant. Lift a matrix-unit complement of the target commutant's radical into the generic source. Projection to its semisimple quotient stays injective and preserves the two primitive represented ranks, computed on radical filtration layers. The resulting integer equations are exactly the **reverse** ordinary-catalyst transport, with a virtual catalyst formed from the catalyst pair commutant's simple multiplicities and two primitive ranks. Indeed the target semisimple algebra embeds into the source semisimple algebra, and decomposition of each source standard module under it gives the reverse multiplicity and two width equations. The original three dimensions were equal, so all three are also equal in this virtual reverse transport. By [three-mode saturation and polynomial cancellation](CATALYST-SPECTRUM.md), this forces the original packet multisets to be identical.

A strong test family is four `MM(n,n,n)` versus

    MM(n,n−1,n) ⊕ MM(n,n+1,n)
    ⊕ MM(n,n,n−1) ⊕ MM(n,n,n+1),      n≥2.

All three variable dimensions equal 4n². In every orientation the source aspect measure is concentrated at one, while the target has the same mass and mean and has nontrivial spread. Thus all strict power and logarithmic aspect inequalities favor the target in **every orientation**, already without a spectral catalyst. Nonetheless no arbitrary border catalyst is possible, because the squared multiplicity gaps are (0,2,2). There is not even a common extreme aspect sector in the orientation with zero gap; the obstruction is not an instance of the earlier peeling argument.

## Complete monomial cancellation for pair-connected catalyst supports

A **monomial border restriction** uses coordinate injections on each variable mode, copies each selected coordinate into one unique source coordinate, and multiplies it by a scalar with integral Laurent valuation in a parameter. Leading values produce the target if every required term has valuation zero and every extra term has positive valuation. We allow all choices of coordinate labels and separate valuations, not a prescribed laser partition.

Form three bipartite pair graphs of a concise catalyst support by projecting its nonzero coordinate triples onto the three pairs of coordinate sets. If all three pair graphs are connected, then for **any ordinary matrix-product sums**, a monomial border restriction from `S⊗C` to `T⊗C` yields a monomial border restriction from S to T. No saturation hypothesis is needed. This is a result about monomial maps only; the commutant-budget obstruction above uses arbitrary linear maps.

For each packet and each fixed shared vertex in a pair graph, the product pair graph is a complete blow-up of the corresponding catalyst pair graph. The original matrix product makes all cross pairs through that vertex available; every catalyst coordinate is active by concision. Thus this piece of the target pair graph is connected. Under a support embedding, all its variables land in the same source pair component, namely in one source packet and with one shared base vertex fixed. Applying this in all three pairs shows that every target packet is assigned one source packet and three maps of its base vertex indices; each target base variable then lands in a single fixed source fiber, independently of its catalyst coordinate. The packet label is the same in all three groups because the pair-label assignments must agree at each variable and the base packet is connected.

Each such fiber has exactly the size of the relevant catalyst coordinate set on both sides. Coordinate injectivity makes the fiber map a permutation of this set, and no two different target base variables can use the same source fiber. The induced base maps are therefore coordinate injections. For every required base term, the three fiber permutations together map the catalyst support into itself. They are bijective there by finiteness, so they preserve the relevant marginals of the uniform distribution on the catalyst support.

Assign a base valuation to each kept source base coordinate by averaging its original valuations over its fiber with those fixed support marginals. On a desired base term, the average sum is zero. On every undesired surviving source base term, all catalyst-supported triples have positive valuation (a monomial map cannot cancel coefficients), so the average is positive. Multiply all averages by the support size to obtain integer valuations. Use the original ordinary coefficients 1 in the base map. This yields exactly the desired base monomial degeneration. ∎

In particular the W tensor, whose support is `(1,0,0),(0,1,0),(0,0,1)`, cannot model any monomial catalyst advantage at any size. The stronger cyclic example in [the radical budget plus cross-commutant bounds](CATALYST-COMMUTING.md) already excludes it even with arbitrary linear maps.

Replay `python3 -B catalyst_rigidity.py | cmp - catalyst_rigidity.json`. It enumerates local support automorphisms and checks all marginals on several catalyst supports, independently verifies the averaged weights in a small ordinary degeneration using W, and cross-checks the strict-profile but impossible family at sizes 2 through 300.
