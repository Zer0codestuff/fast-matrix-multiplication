# F908. Exact double poles cannot have a coalesced maximum-pole short center

Private new obstruction, all characteristics. In a hypothetical saturated length (3t) full (langle2,2,tangle) Laurent arc with error order (m>0) and maximum scalar pole (P=2m), let (H) be the actual maximum-pole labels. Fix any projective residue short ray (a), and let (Gsubseteq H) be exactly the labels with that ray. Choose a common unit short pivot (F876), making their primitive residue short vectors literally equal. Write (kappa_i) for the normalized first determinant jets.

**For every quadratic repair (q), there is at least one mismatched label (kappa_i
e q(A_i^0)) in (Hsetminus G); at even (t), at least two.** In particular one projective ray cannot contain all maximum-pole centers, regardless of the ordering or degree of their transverse jets, even when lower-pole labels have unrelated centers. Nor can there be only one off-ray maximum-pole label: a quadratic can match it. More generally a repair matching all off-ray labels is impossible even if arbitrarily many inconsistent (kappa_i)'s remain on the ray. This is a dispersion condition, not a bound for unrestricted larger poles.

## 1. A coalesced principal block factors through the actual primitive long spans

Use the F876 common finite matrix (R) from the split-flattening correction (before absorbing scalar units is equally convenient). Let (C_0subset W), (B_0subset W^*) be the complete primitive width spans from all labels, of dimensions (c,b); (B_0C_0=0) by F875, so (b+cle t). Put (D_{B,G}=operatorname{span}{B_i^0:iin G}subset Votimes B_0), and similarly (D_{C,G}subset U^*otimes C_0).

For every pair of labels in (G), take the order-(m) coefficient of the actual F875 inverse identity. On the right, **even the diagonal contributes zero**: (s_i^{-1}) has order (2m>m). On the left the residue outside wedges are literally the same for all labels in G, and all lower overlaps vanish. Thus
[
  W_aigl(S_{ij,m}cdot K_1^{-1}
            -B_i^0 K_M^{-1}K_EK_M^{-1}C_j^0igr) W_a=0
]
as a rational identity over the entire safe projected-quotient chart. Here (S_{ij,m}=[epsilon^{-m}B_i C_j]_0) and (E) is the order-(m) tensor error. If (sum_ilambda_i B_i^0=0) in a coalesced row combination, the second term sums to zero, and F875 §2's simple Chow injectivity implies (sum_ilambda_i S_{ij,m}=0) as a **full** physical matrix. The same holds for any coalesced column combination annihilating the (C_j^0) factors. The rank correction (R_{GG}), before absorbing units, subtracts from a single physical contraction of (S_{ij,m}) a bilinear contraction of (E) by the same primitive (B_i^0,C_j^0), so both relations continue to hold. The row/column order of R is reversed under the split convention; the conclusion is unchanged. Absorbing nonzero scalar units does not change rank. Therefore
[
 operatorname{rank} R_{GG}
  le min(dim D_{B,G},dim D_{C,G})
  le 2min(b,c).                                           	ag{1}
]
This inference would be invalid between wedges with differing head residues; the coalesced principal block is essential. It does not assert (R_{GG}=0) pairwise.

## 2. A repair concentrating mismatches forces both long evaluation pencils full

For any repair let (Jsubseteq Hsetminus G) be the mismatched outside labels, (j=|J|). F876 gives a right kernel of dimension at least t of (I-operatorname{diag}(kappa-q)R). All outside coordinates except J are forced zero by the corresponding identity rows. Intersect the kernel further with the (j) equations zeroing J. The resulting space, supported on G, has dimension at least (t-j); its restriction is a kernel of the principal G matrix. Since a vector in this kernel killed by (R_{GG}) is zero, (1) gives
[
 t-jle operatorname{rank} R_{GG}
       le min(dim D_{B,G},dim D_{C,G}).
]

If (j=0), this and (b+cle t) force (b=c=t/2), already impossible at odd t. At even t, equality forces (D_{B,G}=Votimes B_0), (D_{C,G}=U^*otimes C_0). In particular generic single physical evaluations fill both primitive width spans, contrary to F905.

If (j=1) and (t) is even, (2b,2cge t-1) again force (b=c=t/2). Both (D_{B,G}) and (D_{C,G}) have codimension at most one in their physical product spaces. A subspace of codimension at most one in (k^2otimes W') evaluates onto (W') at a generic nonzero covector: failure at covector (v) needs (votimesell) in its annihilator for some nonzero (ell); a fixed annihilator line contains such tensors for at most a single projective (v). Again both pencils are full, contradicting F905. This establishes the dispersion claim.

For odd t and (j=1), if that boundary occurs, the same computation and F905 force ((b,c)=((t+1)/2,(t-1)/2)) or its swap. The smaller side fills its complete physical product; the larger side has evaluation failure and its G-span has codimension exactly two (not ≤1). This is only a necessary profile.

## 3. Relation to previous scopes

F848 used actual punctual support of particular paired width-eight charts with coalesced centers. Here no torus/Borel specialization, no Quot, and no jet interpolation conditions at the coalesced head are used. Lower-pole terms can have unrelated primitive short centers and arbitrary physical long factors; their width components are included in (B_0,C_0), and they are absent only from the maximum-pole Fredholm correction. The proof uses the independently checked F875/F905 sandwich and the prior F876 repair identity. A coalesced-center arc with (P>2m) is not excluded.
