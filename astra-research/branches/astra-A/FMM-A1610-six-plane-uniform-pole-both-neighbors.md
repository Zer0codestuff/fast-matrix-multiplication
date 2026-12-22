# A1610 | One aligned direction forces both neighboring directions outside their six-planes

Let U be the A1463 necessary rank-14 completion and P_h the exact six-planes of A1607. **If a_A is parallel to L_A and rank(U)≤14, then both a_B ∉ P_B and a_C ∉ P_C, for all δ.** The third perturbation in each exclusion is arbitrary; no alignment hypothesis is imposed on it. This extends the pointwise δ≠0 corollary of A1607 to δ=0 and is still a scoped exclusion, not a rank-152 algorithm.

## An affine coefficient invariant in both paired orientations

For every A1607 probe (all 18, all three modes), the commutator rank over its 8-minor is tested with only w-slice changing. If that change has one fixed common row factor or one fixed common column factor, its projected determinant has total degree at most two in the change vector: the update of its commutator matrix has rank at most two, by the commutator-with-rank-one identity (valid with either fixed paired factor). Put J for the special change by the pure pair L⊗L. For a variation R(c) sharing either paired factor, the coefficient of t in F(tJ+R(c)) therefore depends affinely on c and equals [F(J+R(c))−F(−J+R(c))]/2. The quadratic coefficient in t equals that for R=0, already zero in A1607.

The affine slope is actually independent of c for both fixed orientations: A1608/A1609 evaluate each of the 9 regular basis directions on a 45-point degree-eight triangle using exact FLINT rational determinants. All slopes equal the original F1, with no change in any coefficient. Thus a pole in t with arbitrary bounded regular effective vector R has normalized limiting octic a nonzero multiple of F1, which cannot split 4+4 (A1607's absolute quintic).

## Apply in both cyclic versions of the necessary pencil

Put a_A=τL_A≠0, σ=τ−δ_Aδ_B, b=a_B−δ_Bδ_C L_B, c=a_C−δ_Aδ_C L_C. If σ=0, then δ_Aδ_B≠0 and A1607's specialization corollaries cover both exclusions. If σ≠0, A1534 with s=λ+δ_B gives
```
D_B(s)= C + L_A[−(σ/s+δ_A)b L_C − τδ_C L_B L_C + (s−δ_B)L_B c].
```
If a_B∈P_B then b∈P_B. If b=0, a_B nonzero forces δ_B≠0, so A1607 applies directly. Otherwise choose a held B probe with w(b)≠0. Its f,u,v kill b,L_B. Thus only w changes, in a matrix with fixed A paired factor L_A. The coefficient on the pure pair has a nonzero pole −σ w(b)/s while the regular c vector is bounded; the leading octic fails the necessary balanced product test.

In the rotation with C first, A second, B third, A1534 with s=λ+δ_A similarly gives
```
D_C(s)= C + L_A[−(σ/s+δ_B)L_B c − τδ_C L_B L_C + (s−δ_A)b L_C].
```
If a_C∈P_C and c is nonzero, its held C probe has w(c)≠0 and sees only the same pole with the other paired orientation. If c=0, a_C nonzero forces δ_A≠0 and the pointwise specialization applies. This proves the claimed all-δ implication.

Artifacts: FMM-A1608-uniform-plane-pole-nuisance-replay-result.json and FMM-A1609-uniform-plane-pole-transposed-nuisance-result.json, with exact verification scripts. 14,580 nuisance point/direction checks across the two orientations; every six-probe set retains full held dual span with the three reference contractions.
