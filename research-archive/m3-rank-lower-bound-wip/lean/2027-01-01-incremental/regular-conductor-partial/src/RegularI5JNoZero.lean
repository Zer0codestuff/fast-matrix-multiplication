import RegularI5JDimBound
import RegularJNoZeroLiteral
/-! If no singleton relation annihilates the station, all common-zero
literal generators must be nonzero. Even with five omitted labels
the full pure bank would force native row mass nine in at most eight. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem q5_I5_literal_D_no_zero_if_singleton_no_station_ann
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hG:(Gᶜ).card=5) (hJG:J⊆G) (hJ:J.card≤3)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hker:(literalDMap T G axes k).ker=(retainedAlphaLin T G).range)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J)
    (hNot:∀ (i : J) (v r : Fin 3 → K), v ≠ 0 → r ≠ 0 →
      retainedAlphaLin T G (Matrix.vecMulVec v r)=Pi.single (⟨i.val,hJG i.property⟩:G) 1→dotProduct r a≠0) :
    ∀ i:J,literalDMap T G axes k (Pi.single (⟨i.val,hJG i.property⟩:G) 1)≠0 :=by
  classical
  intro i hz
  let X:=labelSpan (K:=K) T.W J
  let iG:G:=⟨i.val,hJG i.property⟩
  have hE0:∀ j:J,literalDMap T G axes k (Pi.single (⟨j.val,hJG j.property⟩:G) 1)=0→
      ∃ r:Fin 3→K,r≠0∧(T.V j.val).mulVec k≠0∧T.W j.val=Matrix.vecMulVec k r∧
        retainedAlphaLin T G (Matrix.vecMulVec ((T.V j.val).mulVec k) r)=Pi.single (⟨j.val,hJG j.property⟩:G) 1∧dotProduct r a≠0:=by
    intro j hj
    let jG:G:=⟨j.val,hJG j.property⟩
    have he:Pi.single jG (1:K)∈(literalDMap T G axes k).ker:=hj
    rw [hker] at he
    obtain ⟨A,hA⟩:=he
    obtain ⟨hv,r,hr,hW,hAeq⟩:=literal_singleton_outer h G k hk hV jG A hA
    rw [hAeq] at hA
    exact ⟨r,hr,hv,hW,hA,hNot j ((T.V j.val).mulVec k) r hv hr hA⟩
  obtain ⟨r,hr,hvi,hW,hA,hOutside⟩:=hE0 i hz
  have hPoint:pointBank k≤X:=pure_pointbank_from_plane_and_row X a k r hOutside hplane (hW ▸ Submodule.subset_span ⟨i,rfl⟩)
  have hDim:Module.finrank K X≤3:=by
    change Module.finrank K (labelSpan (K:=K) T.W J)≤3
    have hh:=finrank_range_le_card (R:=K) (fun j:J=>T.W j.val)
    rw [Fintype.card_coe] at hh
    exact hh.trans hJ
  have hX:pointBank k=X:=Submodule.eq_of_le_of_finrank_le hPoint (by rw [pointBank_finrank k hk,Fintype.card_fin];exact hDim)
  have hPure(j:J):T.W j.val∈pointBank k:=hX.symm ▸ Submodule.subset_span ⟨j,rfl⟩
  have hE1(j:J):∃ r:Fin 3→K,r≠0∧(T.V j.val).mulVec k≠0∧T.W j.val=Matrix.vecMulVec k r∧
        retainedAlphaLin T G (Matrix.vecMulVec ((T.V j.val).mulVec k) r)=Pi.single (⟨j.val,hJG j.property⟩:G) 1∧dotProduct r a≠0:=
    hE0 j (literal_generator_eq_zero_of_pointbank T G axes k haxes ⟨j.val,hJG j.property⟩ (hPure j))
  choose rj hrj hvj hWj hAj hOutj using hE1
  let E:=Submodule.span K (Set.range fun j:J=>Matrix.vecMulVec ((T.V j.val).mulVec k) (rj j))
  let D:G→K:=0
  have hSupport:supported T.rotate (Gᶜ∪J) E:=by
    intro C hC i hi
    have hI:i∈G:=by by_contra hn;exact hi (Finset.mem_union_left _ (Finset.mem_compl.mpr hn))
    have hJi:i∉J:=fun hn=>hi (Finset.mem_union_right _ hn)
    let L:Matrix (Fin 3) (Fin 3) K→ₗ[K]K:=(LinearMap.proj i).comp T.alphaLin
    have hle:E≤L.ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      have hh:=congrFun (hAj j) ⟨i,hI⟩
      change T.alpha (Matrix.vecMulVec ((T.V j.val).mulVec k) (rj j)) i= (Pi.single (⟨j.val,hJG j.property⟩:G) (1:K):G→K) ⟨i,hI⟩ at hh
      have hne:(⟨i,hI⟩:G)≠⟨j.val,hJG j.property⟩:=fun he=>hJi (by have heq:i=j.val:=congrArg Subtype.val he;rw [heq];exact j.property)
      rw [Pi.single_eq_of_ne hne] at hh
      exact hh
    exact hle hC
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hk
  let u:Fin 3→K:=Pi.single p (k p)⁻¹
  have hu:dotProduct u k=1:=by simp [u,single_dotProduct,inv_mul_cancel₀ hp]
  have hRows:∀ j:J,rj j∈rowAggregate E:=by
    intro j
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord (hvj j)
    let C:=Matrix.vecMulVec ((T.V j.val).mulVec k) (rj j)
    have hc:C∈E:=Submodule.subset_span ⟨j,rfl⟩
    have he:(fun p=>C q p)∈rowAggregate E:=Submodule.subset_span ⟨C.transpose,⟨C,hc,rfl⟩,q,rfl⟩
    change ((T.V j.val).mulVec k q)•rj j∈rowAggregate E at he
    have hh:=(rowAggregate E).smul_mem ((T.V j.val).mulVec k q)⁻¹ he
    rwa [smul_smul,inv_mul_cancel₀ hq,one_smul] at hh
  have hMap:X.map (rowApply u)≤rowAggregate E:=by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change Matrix.vecMul u (T.W j.val)∈rowAggregate E
    rw [hWj,Matrix.vecMul_vecMulVec,hu,one_smul]
    exact hRows j
  have hAgg:rowAggregate E=⊤:=by
    apply top_unique
    intro r hr
    apply hMap
    refine ⟨Matrix.vecMulVec k r,hPoint ?_,?_⟩
    · intro q;exact Submodule.mem_span_singleton.mpr ⟨r q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
    · change Matrix.vecMul u (Matrix.vecMulVec k r)=r
      rw [Matrix.vecMul_vecMulVec,hu,one_smul]
  have hd:=row_mass_to_V h.rotate (Gᶜ∪J) E hSupport
  rw [hAgg,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have hm:=activeU_finrank_le T.rotate.rotate (Gᶜ∪J)
  change Module.finrank K (activeV T.rotate (Gᶜ∪J))≤(Gᶜ∪J).card at hm
  have hc:=Finset.card_union_le Gᶜ J
  omega

#print axioms q5_I5_literal_D_no_zero_if_singleton_no_station_ann
end M3Atoms
