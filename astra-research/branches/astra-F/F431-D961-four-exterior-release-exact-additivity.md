# Exact binary additivity through four released exteriors of F429

For the F429 marked unit-slope exceptional integer 49-tape, binary reduction of the last 17 atoms is the exact-rank-17 D961 core. Let P_J be any k of the first 32 whole exterior atoms, reduced modulo two. For every k≤4 and every J of that size,
[
                     operatorname{R}_{mathbf F_2}(R_2+P_J)=17+k .
]
An exact length-48 integral tape that kept the marked atoms would therefore have to modify or release **at least five** of these 32 summands. This is only an exclusion with the other exterior atoms fixed, not a result about all rank48 formulas or an equality for arbitrary exterior gauges. For k=5, the present certificate resolves 201,184 of the 201,376 release sets; the other 192 form a single candidate class under the serialized symmetry and are not ruled out here.

## Two exact improvements to F430

**Coloop peel.** If one released atom's factor is outside the sum of the core support and the other packet-factor spans in two distinct modes, then this atom increases rank by one. Indeed choose one input direction quotient by the earlier packet support and charge one substitution there; in the opposite mode use a retraction annihilating the same atom while fixing all earlier packet factors. In code each such independence condition is exactly a coloop of the packet-factor quotient space; one recurses only from previously *certified* packet sizes. This proves all 496 two-releases and all 4,960 three-releases directly, and 35,600 of the four-releases. The earlier, independently counted sequential proof in F430 also covered every triple.

**Transverse end-projections.** Start by charging q_A for the actual exterior marginal of the packet along A, as in F430, and apply an arbitrary resulting A retraction f_A killing those q_A decomposition slots. Let I be the indices with f_A(e_{A,i})≠0. The inactive packet factors necessarily span a space disjoint from the A core. Enumerate all I with that property. For each I we may select possibly different sets H⊂I to kill by a B retraction and I\H to kill by C. Require both groups' appropriate original factor spans disjoint from their respective core supports. Then valid concluding retractions exist and all released exterior terms disappear from the transformed tensor, regardless of what f_A did to their A factors.

This already suffices when q_A=k. When q_A<k, additionally require the original C factors on I independent. It follows that the actual external B marginal of f_A P has rank equal to the rank r_B(I) of the quotient B factors on I, since the nonzero dyads f_A(e_A)⊗e_C on I are independent. Modulo the quotient-factor span of H, at least r_B(I)−r_B(H) independent directions remain in that marginal, hence in the factor span of any remaining decomposition. We can choose that many additional actual decomposition factors with quotient directions independent modulo the required B-killed group, and choose one B retraction annihilating those actual slots *and* the factors for H. Their combined preimage span is disjoint from the B core because the quotient group from H was injective and the new directions are independent modulo it. A C retraction annihilating the complementary group now finishes the reduction to R₂. The original decomposition is charged at least q_A+r_B(I)−r_B(H) for every possible I. This argument does not presuppose independent original factors except the C independence explicitly verified in that branch.

## Finite proof data

| Released k | Packet count | Coloop peel | Sequential | Transverse after initial charge | Unresolved |
|---:|---:|---:|---:|:---|---:|
| 1 | 32 | 0 | 32 | — | 0 |
| 2 | 496 | 496 | 0 | — | 0 |
| 3 | 4,960 | 4,960 | 0 | — | 0 |
| 4 | 35,960 | 35,600 | 0 | 288 after q_A=3; 72 after q_A=4 | 0 |
| 5 | 201,376 | 200,608 | 0 | 576 after q_A=4 | 192 |

These are all subsets, not symmetry-projected counts. The 192 unresolved five-releases are listed explicitly. For example their first representative is zero-based (0,1,2,14,19). The fact that the optional search puts them in one serialized orbit is not a hypothesis of the proof.

Replay `python3 f430-replay/verify_F431_transverse_four_release.py 5` (omit 5 for only the theorem through four). It loads the canonical F429 ambient atoms and F428/F424 rank-17 core data. All subspace decisions use exact binary integer row masks; no heuristic ranking or numerical tolerance. The unconditional upper 17+k is the original exact packet plus any released exteriors.
