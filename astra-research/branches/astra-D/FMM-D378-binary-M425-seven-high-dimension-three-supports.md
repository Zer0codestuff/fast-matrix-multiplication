# Seven high terms force both supports of any three-tag palette to have dimension three

Use the d19 w7 enlarged direct palettes of D358. Their physical sum L' has dimension 13; seven independent projected high diagonals come from both diagonal representatives of each high rectangle. Consider any palette T of dimension three, normalize its clean tag to u⊗v and diagonal representatives to a⊗v,u⊗b. Its B-support must have dimension≥3 (`4·2−3=5<7`), and A-support cannot have dimension≤1. Suppose that its A-support U0 has dimension two. As `dim(U0⊗V)=10`, the seven independent diagonals u⊗b force

    L' ∩ (U0⊗V) = T.

Choose a rank-one basis of T. Its three B factors form a linearly independent triple by the B-support bound. Its A factors must be all three distinct nonzero rays of U0. Otherwise there is a nonzero φ on U0 taking value one on just one of the three basis A factors, and all rank-one exit tags with φ(u)=1 have the same B factor v (apply φ⊗id to T). The seven diagonals span `(U0⊗V)/T`, so among these exit highs there are four with independent b classes modulo span(v). Their a factors live in the quotient U/U0 of dimension two, so some nonempty subset of those highs has sum a in U0. On this subset, sum the congruence `u_h⊗b_h+a_h⊗v∈L'`: because the remaining term lands in U0⊗V, it belongs to T. Applying φ⊗id contradicts the independence of the chosen b classes. Thus all three basis A factors are distinct.

Only the three basis dyads are nonzero rank-one rays in T: any sum of at least two of the three has independent B factors and rank at least two since the A labels are distinct. For each of its tags u_i⊗v_i, the cross

    T ∩ (u_i⊗V + U0⊗v_i)

is just its line. Project onto `(U0/span(u_i))⊗(V/span(v_i))`: the other two A images are equal nonzero, but the other two B images are independent, so neither combination cancels. Now within any group of highs with that fixed tag, at most two can occur. Otherwise take a nonempty subfamily whose a factors sum in U0, using `dim(U/U0)=2`. Its sum of diagonal identities belongs to T and to this cross. Projecting on V/span(v_i) shows that the sum of b's lies in span(v_i), contradicting independence of the group's projected u_i⊗b diagonals. The three groups would provide at most six highs, not seven. This excludes U0 of width two.

Consequently every dimension-three enlarged palette in the d19 w7 profile is a matched triple of independent A and B ray factors. No constraint on either other palette is used, and this does not exclude w7 globally.
