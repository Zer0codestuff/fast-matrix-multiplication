# A1333 — Exact rank 10 for one-plus residual 59 (over Q and C)

The ten-product core from A1320 on stock indices [33,34,35,36,37,38,129,130,131,152] has exact rank 10 over both Q and C. This closes that closure packet, not all rank-152 possibilities for 6³. The proof does not assume any choice of six-term quotient frame and overrides the previous bounded searches A1328–A1331.

## Spectral pin lemma

Let M_i be the n×n slices of a tensor of rank at most r=n+k, with an invertible linear combination T. Write Y_i=M_i T⁻¹. In a rank-r decomposition choose the reference generically so that each summand's slice coefficient at T is nonzero. After rescaling, Y_i=P D_i J with P J=I_n, D_i diagonal and simultaneously diagonal in the original product basis. In a basis with first n dimensions im J and last k dimensions ker P, these diagonals have blocks [Y_i U_i; V_i E_i]. Consequently [Y_i,Y_j]=U_j V_i−U_i V_j and commutator rank is at most 2k.

At a fixed reference suppose the common sum of commutator images L has dimension 2k, the common intersection of kernels K has codimension 2k, a commutator of linear combinations attains rank 2k, and all Y_i preserve K and L. The Y_i commute on K and modulo L, by definition. For any other invertible reference within the slice space, normalization replaces Y_i by Y_i H⁻¹ for invertible H in their span; these new operators preserve K,L, commute on K and modulo L, and hence have commutators with image in L and kernel containing K. The rank-2k condition survives generically by the nonzero minor at the fixed reference. Thus work at the generic reference required by the hypothetical decomposition. For every pair of linear slice combinations with commutator rank 2k, the spans of the two U blocks together must be precisely L, and the two V row spaces together must be precisely the annihilator of K. These pairs form a nonempty Zariski open set, so linearity gives im U_i⊂L and V_i K=0 for every i.

Suppose k0∈K and ℓ∈L^⊥ are common right and left eigenvectors of all Y_i with the *same* character χ_i and ℓk0≠0. Then Jk0 and ℓP are simultaneous eigenvectors of the commuting diagonal D_i (on the right and left respectively), by the vanishing just shown. In the coordinate group with eigencharacter χ, change basis to Jk0 plus a basis of the kernel of ℓP within that group. This operation only mixes terms with the same projective slice coefficient and preserves their sum. The dual of the first new coordinate is ℓP/(ℓk0), so one product is precisely the tensor with slices χ_i k0 ℓ T/(ℓk0). This tensor does not depend on the generic reference: when T is replaced by HT, k0 and ℓ remain eigenvectors, χ_i scales by the inverse eigenvalue of H, and ℓT scales by that eigenvalue.

The argument applies to the *unchanged tensor* and its current decomposition, not a peeled tensor. Hence it can be repeated in a different mode so long as previous pinned products are not in the projective coefficient group that is about to be mixed. It remains valid for repeated characters; no uniqueness assumption is made. Conversely the argument is about ordinary rank, not border rank.

Background: [Koiran, On tensor rank and commuting matrices](https://arxiv.org/abs/2006.02374) and [Landsberg–Manivel, Generalizations of Strassen's equations](https://arxiv.org/abs/math/0601097) give the commuting extension background. No global novelty claim is made for the lemma.

## Replay on the compact core

The projection and rational certificates are in FMM-A1334-independent-spectral-pin-replay-result.json. Ranks of the two commutator spaces are 4, invariant subspaces have dimensions 4 and 3, and rank-four witnesses exist in each of the three orientations. With e_i the compact coordinate elements, the three pinning tensors (coefficient included) are
- (e0−e2−e3) ⊗ e5 ⊗ (e5+e6);
- (e5+e6) ⊗ (e1−e3−e4) ⊗ e5;
- −e5 ⊗ (e5+e6) ⊗ (e0+e1−e3).

In every mode their three factor lines are distinct, so all three are present simultaneously after the three rebasings if there had been a nine-term decomposition. Their pairings at the certificate references are −1/11, −1/22, +1/5, respectively. Their removal leaves a tensor with an exact 5³ projection and an invertible reference slice of determinant 2688, with a commutator 3-minor −1/25088. A width-six decomposition would have commutator rank at most 2, contradiction. Independently the same residual has degree-two Koszul rank 38, exceeding 6×6. The original ten explicit products give the upper bound. Rank≤8 already fails directly because the original commutator rank is 4 and n=7.

Reproduction: from this branch run ../../../.local/env/bin/python -Bu fmm_a1333_width10_split_forced_cycle_triples.py (factor extraction, modular Koszul) and ../../../.local/env/bin/python -Bu fmm_a1334_independent_spectral_pin_replay.py (independent rational replay using no other branch code). Both refuse overwriting their existing JSON output; use a scratch copy within this branch to rerun or import and call the calculation helpers. No search data or remote code is executed.
