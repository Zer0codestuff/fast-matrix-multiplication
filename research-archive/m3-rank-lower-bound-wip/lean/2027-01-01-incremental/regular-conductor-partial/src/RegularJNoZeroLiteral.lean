import RegularLiteralSingleton
/-! A zero literal generator on the common-zero set J forces the
entire special pointbank into W_J. Then every J generator is zero,
and the singleton physical A testers have full row aggregate three
but use at most seven labels, contradicting native row mass nine. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def pureOuterRow (k:Fin 3→K) : (Fin 3→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K where
  toFun r:=Matrix.vecMulVec k r
  map_add' r s:=Matrix.vecMulVec_add k r s
  map_smul' t r:=Matrix.vecMulVec_smul t k r

theorem pureOuterRow_range (k:Fin 3→K):(pureOuterRow k).range=pointBank k:=by
  apply le_antisymm
  · rintro _ ⟨r,rfl⟩ q
    exact Submodule.mem_span_singleton.mpr ⟨r q,by funext p;simp [pureOuterRow,Matrix.vecMulVec_apply,mul_comm]⟩
  · intro M hM
    obtain ⟨r,hr⟩:=pointBank_outer_exists k M hM
    exact ⟨r,hr.symm⟩

theorem pure_pointbank_from_plane_and_row
    (X:Submodule K (Matrix (Fin 3) (Fin 3) K)) (a k r:Fin 3→K)
    (hr:dotProduct r a≠0)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈X)
    (hout:Matrix.vecMulVec k r∈X): pointBank k≤X:=by
  intro M hM
  obtain ⟨s,hs⟩:=pointBank_outer_exists k M hM
  let t:=dotProduct s a/dotProduct r a
  let v:=s-t•r
  have hv:v∈(dotLin a).ker:=by
    change dotProduct a (s-t•r)=0
    rw [dotProduct_comm,sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ hr,sub_self]
  have he:s=v+t•r:=by dsimp [v];abel
  rw [hs,he,Matrix.vecMulVec_add,Matrix.vecMulVec_smul]
  exact X.add_mem (hplane ⟨v,hv⟩) (X.smul_mem t hout)

theorem literal_generator_eq_zero_of_pointbank
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (axes:Fin 2→Fin 3) (k:Fin 3→K)
    (haxes:∀ j,k (axes j)=0) (i:G) (hi:T.W i.val∈pointBank k):literalDMap T G axes k (Pi.single i 1)=0:=by
  classical
  obtain ⟨r,hr⟩:=pointBank_outer_exists k _ hi
  have he:dropResponseRows axes (T.W i.val)=0:=by
    rw [hr]
    funext p
    change k (axes p.1)*r p.2=0
    rw [haxes,zero_mul]
  change ∑ j:G,((Pi.single i (1:K):G→K) j)•Matrix.vecMulVec (dropResponseRows axes (T.W j.val)) ((T.V j.val).mulVec k)=0
  simp [Pi.single_apply,ite_smul,he,Matrix.zero_vecMulVec]

theorem q5_literal_D_no_zero_on_J
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G J:Finset I) (hG:(Gᶜ).card=4) (hJG:J⊆G) (hJ:J.card≤3)
    (a s k:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hker:(literalDMap T G axes k).ker=(retainedAlphaLin T G).range)
    (hplane:∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J) :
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
    exact ⟨r,hr,hv,hW,hA,I4_singleton_row_nonorthogonal h G hG a s ha hs h3 hsub jG ((T.V j.val).mulVec k) r hv hr hA⟩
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

#print axioms q5_literal_D_no_zero_on_J
end M3Atoms
