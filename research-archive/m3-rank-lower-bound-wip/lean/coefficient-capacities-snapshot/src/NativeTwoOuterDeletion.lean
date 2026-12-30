import NativeDisjointPivots
import NativePartialTranspose
import NativeFourFull
/-! Full-aggregate native test space whose physical (2,2) entry
vanishes; any three-dimensional subspace also killing the two outer
lanes allows two disjoint three-pivot deletions. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q I:Type*} [Field K] [IsAlgClosed K] [Fintype Q] [Fintype I]

def lastRowLin : Matrix (Fin 3) Q K→ₗ[K](Q→K) where
  toFun M:=M 2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def lastColLin : Matrix Q (Fin 3) K→ₗ[K](Q→K) where
  toFun M q:=M q 2
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem lastRow_surj : Function.Surjective (lastRowLin (Q:=Q) (K:=K)) := by
  classical
  intro x
  refine ⟨Matrix.vecMulVec (Pi.single 2 (1:K)) x,?_⟩
  funext q
  change (Pi.single (M:=fun _ : Fin 3=>K) 2 (1:K)) 2*x q=x q
  simp [Pi.single_apply]

theorem lastCol_surj : Function.Surjective (lastColLin (Q:=Q) (K:=K)) := by
  classical
  intro x
  refine ⟨Matrix.vecMulVec x (Pi.single 2 (1:K)),?_⟩
  funext q
  change x q*(Pi.single (M:=fun _ : Fin 3=>K) 2 (1:K)) 2=x q
  simp [Pi.single_apply]

theorem projected_span_top {X Y:Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [Module.Finite K X] [Module.Finite K Y]
    (G:Finset I) (u:I→X) (F:X→ₗ[K]Y) (hF:Function.Surjective F)
    (hu:labelSpan (K:=K) u G=⊤) :
    labelSpan (K:=K) (fun i=>F (u i)) G=⊤ := by
  have he := congrArg (fun H:Submodule K X=>H.map F) hu
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr hF] at he
  rw [show labelSpan (K:=K) (fun i=>F (u i)) G=(labelSpan (K:=K) u G).map F from by
    unfold labelSpan
    rw [Submodule.map_span,← Set.range_comp]
    rfl]
  exact he

theorem projected_independent_quotient {X Y:Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (G:Finset I) (u:I→X) (F:X→ₗ[K]Y)
    (hli:LinearIndependent K (fun i:↥G=>F (u i.val))) :
    LinearIndependent K (fun i:↥G=>F.ker.mkQ (u i.val)) := by
  apply LinearIndependent.of_comp (F.ker.liftQ F le_rfl)
  have hh : (F.ker.liftQ F le_rfl) ∘ (fun i:↥G=>F.ker.mkQ (u i.val))=(fun i:↥G=>F (u i.val)) := by
    funext i
    rfl
  rwa [hh]

theorem native_last_two_pivots
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (hcol:Module.finrank K (colAggregate E)=3) (hrow:Module.finrank K (rowAggregate E)=3)
    (hzero:∀ C∈E,C 2 2=0)
    (F:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hFE:F≤E) (hF3:Module.finrank K F=3)
    (hFrow:∀ C∈F,∀ j,C 2 j=0) (hFcol:∀ C∈F,∀ j,C j 2=0) :
    15≤G.card := by
  classical
  let G':=supportUnion T G E
  have hG' := supportUnion_supported G E hE
  have hGc:=Finset.card_le_card (supportUnion_subset T G E)
  change G'.card≤G.card at hGc
  have hU9:=col_mass_to_U h G' E hG'
  have hV9:=row_mass_to_V h G' E hG'
  rw [hq,hcol] at hU9
  rw [hq,hrow] at hV9
  have hU : activeU T G'=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin,hq]
    have hn:=Submodule.finrank_le (activeU T G')
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin,hq] at hn
    omega
  have hV : activeV T G'=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin,hq]
    have hn:=Submodule.finrank_le (activeV T G')
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin,hq] at hn
    omega
  let u:=fun i=>lastRowLin (T.U i)
  let v:=fun i=>lastColLin (T.V i)
  have hu : labelSpan (K:=K) u G'=⊤:=projected_span_top G' T.U lastRowLin lastRow_surj hU
  have hv : labelSpan (K:=K) v G'=⊤:=projected_span_top G' T.V lastColLin lastCol_surj hV
  obtain ⟨C,hC⟩:=generic_coeff_nonzero T G' E (supportUnion_form_nonzero T G E)
  have hγ : ∀ i∈G',T.gamma C.val i≠0:=hC
  have hmix : ∀ f:(Q→K)→ₗ[K]K,∑ i∈G',(T.gamma C.val i*f (v i)) • u i=0 := by
    intro f
    obtain ⟨x,hx⟩:=dotLin_surjective f
    let B : Matrix (Fin 3) Q K:=Matrix.vecMulVec (Pi.single 2 (1:K)) x
    have hh:=congrArg lastRowLin (h.mul_cycleCB C.val B)
    rw [map_sum] at hh
    simp_rw [map_smul] at hh
    have hb (i:I) : T.beta B i=f (v i) := by
      rw [← hx]
      change (∑ s,∑ q,((Pi.single (M:=fun _ : Fin 3=>K) 2 (1:K)) s*x q)*T.V i q s)=dotProduct x (fun q=>T.V i q 2)
      rw [Finset.sum_comm]
      simp [Pi.single_apply,ite_mul,dotProduct]
    simp_rw [hb,mul_comm (f (v _) )] at hh
    have hz : lastRowLin (C.val*B)=0 := by
      funext q
      change ∑ s,C.val 2 s*((Pi.single (M:=fun _ : Fin 3=>K) 2 (1:K)) s*x q)=0
      simp [Pi.single_apply,ite_mul,mul_ite,hzero C.val C.property]
    rw [hz] at hh
    rw [← hh]
    apply Finset.sum_subset (Finset.subset_univ G')
    intro i hi hnot
    simp [hG' C.val C.property i hnot]
  obtain ⟨J,hJ,L,hL,hJc,hLc,hJli,hLli⟩:=disjoint_literal_pivots G' u v (T.gamma C.val) hu hv hγ hmix
  let R1 := (lastRowLin (Q:=Q) (K:=K)).ker
  have hR1 : ∀ C∈F,∀ B:Matrix (Fin 3) Q K,C*B∈R1 := by
    intro C hC B
    apply LinearMap.mem_ker.mpr
    funext q
    change ∑ s,C 2 s*B s q=0
    simp [hFrow C hC]
  have hFsup : supported T G' F := fun C hC i hi=>hG' C (hFE hC) i hi
  obtain ⟨T1,hT1,hE1,hV1⟩:=native_graph_delete_U G' F (nativeThirdExact_of_exact h F) hFsup
    R1 hR1 J hJ (projected_independent_quotient J T.U lastRowLin hJli)
  let tr := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  let F' := F.map tr
  let T2 := T1.reverse.rotate
  have hT2 : nativeThirdExact T2 F' := nativeThirdExact_transpose hT1
  have hE2 : supported T2 (G'\J) F' := supported_partial_transpose hE1
  have hF'3 : Module.finrank K F'=3 := by
    rw [← (Submodule.equivMapOfInjective tr (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective F).finrank_eq,hF3]
  have hR2 : ∀ C∈F',∀ B:Matrix (Fin 3) Q K,C*B∈R1 := by
    rintro C ⟨C',hC',rfl⟩ B
    apply LinearMap.mem_ker.mpr
    funext q
    change ∑ s,C' s 2*B s q=0
    simp [hFcol C' hC']
  have hLli' : LinearIndependent K (fun i:↥L=>lastRowLin (T2.U i.val)) := by
    convert hLli using 1
    funext i q
    change T1.V i.val q 2=T.V i.val q 2
    rw [hV1]
  obtain ⟨T3,hT3,hE3,_⟩:=native_graph_delete_U (G'\J) F' hT2 hE2 R1 hR2 L hL
    (projected_independent_quotient L T2.U lastRowLin hLli')
  have h9 := native_three_partial (T:=T3) (by simp) (by simp) ((G'\J)\L) F' hT3 hE3 hF'3
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hL,Finset.card_sdiff,Finset.inter_eq_left.mpr hJ,hq] at h9
  rw [Module.finrank_fintype_fun_eq_card,hq] at hJc hLc
  omega

#print axioms native_last_two_pivots
end M3Native
