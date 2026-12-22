# Six independent exterior palettes and their exact eight-dimensional core supports

Take the accurate rational formula of Dumas–Pernet–Sedoglavic for multiplying 4×4 matrices, [arXiv:2603.18699](https://arxiv.org/abs/2603.18699), in cyclic-trace order U,V,W. Keep the 32 *labels* whose three factors are all rank-one matrices, but independently vary their projective point/covector palettes at the three physical vertices. There are two parameters at each vertex. The resulting 32 whole summands are specified below without using existence of a core completion. The difference between the target and their sum has multilinear rank at most (8,8,8) on the entire regular parameter domain, and exactly (8,8,8) on a nonempty Zariski open containing the base. This is a linear-support theorem, **not** a 16-summand completion or yet an exact seven-parameter decomposition.

## Exterior family

At physical vertex a, write (u_{a,h}) for the left projective direction of exterior factor h in mode a, and (v_{a,h}) for the right projective direction of the same label in preceding mode a−1; a is cyclic and h=1,…,32. Extract the palette from the specified rows/columns of the D883 chart at vertex 0 and D881 at vertex 2. At vertex 1, use the vertex 2 family, conjugating by its rational palette matching G and using independently the ordered point and covector representative labels matched at the base. These two relabelings are fixed; each middle-vertex point and covector at the base matches the projective ray in the original slot, while the other two vertices use the original orders. The four exact source/transform quantities are included in the replay. Distinct slots may use the same projective ray; choosing any fixed file representative whose coefficient at the origin is nonzero is valid on its regular domain.

Let (P_{a,h}=u_{a,h}v_{a,h}/(v_{a,h}u_{a,h})), an ordinary (4	imes4) trace-one projector, and let (P_{a,0}=I_4). For each exterior slot, its three factors in the original order are proportional to (u_{a,h}v_{a+1,h}); their whole atom is determined by normalizing the product trace of its three factors to 1. This is regular when all pairing denominators are nonzero. After regrouping the tensor legs as the three *physical-vertex pairs*, the residual is
[
  sum_{h=0}^{32} epsilon_h, P_{0,h}otimes P_{1,h}otimes P_{2,h},
  qquad epsilon_0=1,quad epsilon_{h>0}=-1.
]
The three identities in the h=0 term are the three matching-index conditions of the ordinary target. The cyclic permutation of the six coordinate indices is undone before asking for a mode flattening: rows in mode a are ((i,ell)) (local first index at vertex a and local second index at vertex a+1).

## Exact certificate

At each vertex choose a common denominator for these 33 four-by-four matrices, including the identity, and take the coefficient span of the resulting sixteen coordinate rows of length 33. Each span has rank 25 over Q, directly by rational row reduction. Let (B_c) denote any explicit row basis. For a fixed axis a and b=a+1, c=a+2, define a 16×400 matrix with entry in row ((i,ell)), column ((j,k,t)), given by
[
 sum_hepsilon_h widetilde P_{a,h}[i,j]widetilde P_{b,h}[k,ell]B_c[t,h].
]
The actual mode flattening has columns in the span of these 400 columns because each coordinate polynomial of the third local numerator family lies in the span of (B_c). The eight distinct left-kernel vectors on axis a use degree at most two in each of the two neighboring pairs of parameters. Their 3,200 polynomial vanishing entries per axis were verified directly over Q. Their exact rank is eight by evaluation at (77,19,23,11), as tested by rational row reduction. Thus the rational-function flattenings have rank at most eight, so all relevant minors vanish as polynomial identities and every defined specialization satisfies the upper bound. The exact base mode ranks are all eight. This also handles a point where the chosen eight syzygies themselves specialize dependently.

The vectors were discovered mod 1009 and mod 1013; no modular agreement is needed for the proof. The serialized-kernel replay checks degree, rank and all 9,600 rational vanishings independently of that discovery. Tape `replay-D937-DPS48-six-palette-rank8-certificate.json`, SHA-256 `bef870fb7b8efb646d17753749c170d0759bb46d80e79dc7b7fc0c3fd95537a5`; script `replay_D937_DPS48_six_palette_rank8_certificate.py`. The construction is stated in characteristic zero; no claim that the several support-minor integers are units in other characteristics.

## Next necessary check

The exact isolated 16-summand rank-two core D901 can move on a one-parameter curve at the original six palette parameters. D938/D939 found no rank-two minor or Brent obstruction through degree 42 along a jointly varying modular direction. Finite jets do not prove that the profile germ is seven-dimensional or imply a rational simultaneous parametrization. The support theorem is exact regardless of the core completion.
