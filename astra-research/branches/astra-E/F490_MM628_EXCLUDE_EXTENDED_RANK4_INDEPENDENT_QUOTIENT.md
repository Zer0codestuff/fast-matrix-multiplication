# No extended rank-four h=9 chart with independent scalar quotient covectors

Conditional 6×2×8 exact over Q, hypothetical R68. This eliminates the rank-four subcase of F487, all signatures (including degenerate E), not the span-one covector subcase or a global 69 theorem.

Use the unique Hessian rank-one line P(E) from F487. On the nonreference left directions L of dimension5 let L' be the three-dimensional orthogonal annihilator of E (meaning every v∈E evaluates zero on x∈L', so always dim3 even if E is isotropic). Let D' be the diagonal ratios spanned by the identity reference and L', dimension4. The preimage of Sym²E in the enlarged Z under S has dimension ker S+3 = 4+3=7. Its intersection V with the physical J therefore has dimension at least6. By construction D'·V⊂Z. Strong normalization gives dim(D' V)≥4+dim V−1≥9. Hence dim V=6, D' V=Z, and D'×V→Z is a nonsingular product of **minimal** dimension nine. The same argument applies whenever this six-dimensional physical V occurs also in the extended rank-five case.

The minimal nonsingular product has bijective projective evaluation groups on its two input sides. This follows by the F421 hyperplane growth argument: the fibre over either projective ray has dimension exactly one, since a two-dimensional fibre would force the product on the complementary input hyperplane below minimal dimension. All slots are covered because D' V=Z contains the full physical J. In the normalized diagonal frame, D' evaluates as constant within each such group (the reference identity is one), and Z consists of weighted group words, with fixed nonzero within-group amplitudes. Let g be the number of groups; necessarily g≥9.

## g≥11 or g=9: independent two-column shifts

For g≥11, Vallès Thm 3.1 applies to the minimal D' (dim4) × V (dim6) product: there are at least 11 unstable hyperplanes on P⁵, giving binary convolution with product evaluation degree≤8 and D' degree≤3. Write T for the evaluation diagonal at distinct finite nonzero nodes as usual. The physical J is a hyperplane of Z, so the common right subspace J∩T⁻¹J has dimension at least 16−10=6. The three consecutive left shifts inside D' give at least 18 independent output differences in W T ker W, by the F438/F449 argument. On the other hand P=D Z contains D' Z, which contains all weighted evaluations degree≤11. Therefore P∩T⁻¹P contains the degree≤10 evaluations of dimension at least11. It follows dim W T ker W≤20−11=9, contradiction.

For g=9, Z is the entire weighted group code. Choose a nonconstant member T of D' (if needed add a scalar multiple of the identity to avoid zeros). It preserves Z and hence P=D Z. The identity→T left shift and dim(J∩T⁻¹J)≥16−9=7 give seven independent output differences, since the identity and T are independent physical left directions. But dim W T ker W≤20−14=6. Contradiction.

## g=10: an exact group-density contradiction

Now Z is a hyperplane in the ten-dimensional weighted group code, with a nonzero relation c=(c_i). Every c_i is nonzero. Indeed, if the support S of the relation has size k, and ranks of the D' and V evaluation rows on S are r,s, then r+s≤k by the pure-tensor relation with invertible weights on S. If r<4, the kernel of the D' evaluations on S is a nonzero (4−r)-dimensional family; its nonsingular product with V lives in the 10−k complementary coordinates and has dimension at least 9−r. Hence r≥k−1. Similarly if s<6 then s≥k−1. If both are deficient this forces k≤2, impossible for distinct nonzero projective pure rows. If exactly one is deficient, r+s>k; if neither is deficient, k≥10. This proves full support.

Because D' contains a nonconstant group word, and c has full support, D' Z already spans the whole ten-dimensional weighted group code: a diagonal nonconstant group multiplier cannot preserve its codimension-one parity hyperplane. This code therefore lies in P.

For each group i, let Q_i be the image of restrictions of full D to that group's coordinates modulo the constant group direction; set r_i=dim Q_i. It is at most two because D' is killed (D/D' has dimension2). Let L_i⊂D* be the image of Q_i^* by the dual evaluation. The image of D⊗Z in the direct sum of the Q_i is calculated after dividing by each group's fixed nonzero amplitude, so it is spanned by (z_i q_i(d))_i. Its annihilator consists of tuples ℓ_i=c_i ℓ for a common ℓ∈∩L_i, because Z has just the parity c and all c_i are nonzero. Thus its dimension is
  Σ r_i − dim(∩ L_i).
Since the weighted group code of dimension 10 lies in P and is killed by this quotient, that image dimension is at most 14−10=4. Also dim(∩L_i)≤2, hence Σ r_i≤6.

But every three groups support a nonzero physical J word: J is an eight-dimensional subspace of the ten-dimensional group code, so it intersects each coordinate three-space. Strong normalization says this word supports six independent full D evaluations. The span from those three groups has dimension at most Σ_(i in S)(1+r_i), so each triple satisfies Σ_(i in S) r_i≥3. Summing all triples gives Σ r_i≥10, contradiction.

All g are excluded. In particular at extended max rank5, where the analogous Hessian-square preimage in Z has dimension6, it cannot lie wholly inside the physical J: its physical intersection has exactly dimension5. Original rank68 remains open in h8, and in h9 outside this eliminated subcase.

Primary convolution source: Vallès, https://jvalles.perso.univ-pau.fr/mathzeit.pdf, Thm 3.1.
