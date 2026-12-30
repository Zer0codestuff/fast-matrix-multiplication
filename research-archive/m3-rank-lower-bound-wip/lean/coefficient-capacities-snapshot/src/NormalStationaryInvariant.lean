import NormalStationaryGuard
import RestrictedConductor
/-! Invariance of a codimension-one residual conductor forces its physical
normal-row station space to have dimension at most three. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K I X : Type*} [Field K] [Fintype I] [AddCommGroup X] [Module K X]

theorem invariant_le_of_class_le_literal (p : I→X→ₗ[K]K) (D E : Submodule K (I→K))
    (hinv : DiagInvariant p D)
    (hclass:∀ i x,x∈D→classMask p i x=x→x∈E) : D≤E := by
  classical
  intro x hx
  let F:=Finset.univ.image p
  have hex (f : ↥F) : ∃ i,p i=f.val := by
    obtain ⟨i,hi,he⟩:=Finset.mem_image.mp f.property
    exact ⟨i,he⟩
  choose i hi using hex
  have hsum : (∑ f : ↥F,classMask p (i f) x)=x := by
    funext j
    simp only [Finset.sum_apply]
    let fj : ↥F := ⟨p j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    rw [Finset.sum_eq_single fj]
    · simp [classMask,hi,fj]
    · intro f hf hne
      have he : p j≠p (i f) := by
        intro he
        apply hne
        exact Subtype.ext ((hi f).symm.trans he.symm)
      simp [classMask,he]
    · simp
  rw [← hsum]
  apply Submodule.sum_mem
  intro f hf
  exact hclass (i f) _ (classMask_mem hinv (i f) x hx) (classProj_idempotent p (i f) x)

/-- Stationary representatives for an exact codimension-one residual
are still literal rank-one physical tests. -/
theorem MatrixTape.RestrictedExact.normal_stationary_rep_outer
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N : Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h : T.RestrictedExact (normalTests (K∙N)))
    (eta : Fin 3→K) (heta : eta∉normalRankOneColumns (K∙N))
    (u₀ : Fin 3→K) (h1 : ∀ j,T.maskLin eta u₀ j=1)
    (d:I→K) (hd:d∈T.conductorD eta) (i:I) (hi:d i≠0)
    (hclass:∀ j,d j≠0→∀ u,T.maskLin eta u j=T.maskLin eta u i) :
    ∃ b : Fin 3→K,b≠0∧T.gamma (Matrix.vecMulVec ((T.U i).mulVec eta) b)=d := by
  classical
  have hdim := normalTests_finrank (K∙N)
  rw [finrank_span_singleton hN] at hdim
  simp only [Fintype.card_fin] at hdim
  have hγ := h.gamma_injective_codim2 (by simp) (by simp) (by omega)
  obtain ⟨C,hC⟩:=T.exists_conductor_rep eta d hd
  have hCu₀:T.gamma (C u₀)=d := by funext j; rw [hC,h1,one_mul]
  have hCeq (u:Fin 3→K) : C u=T.maskLin eta u i • C u₀ := by
    apply hγ
    rw [map_smul]
    funext j
    change T.gamma (C u) j=T.maskLin eta u i*T.gamma (C u₀) j
    rw [hC,hCu₀]
    by_cases hj:d j=0
    · simp [hj]
    · rw [hclass j hj u]
  let a:=(T.U i).mulVec eta
  let b:=Matrix.vecMul u₀ (C u₀)
  have he:C u₀=Matrix.vecMulVec a b := by
    ext p s
    have hh:=h.conductor_reciprocity eta heta d C hC u₀ (Pi.single p 1)
    rw [hCeq (Pi.single p 1),T.maskLin_dot,single_dotProduct,one_mul,Matrix.vecMul_smul] at hh
    have hp:=congrFun hh s
    change (Matrix.vecMul (Pi.single p 1) (C u₀)) s=a p*b s at hp
    simpa [Matrix.single_one_vecMul,Matrix.vecMulVec_apply] using hp
  have hb:b≠0 := by
    intro hb0
    have hC0:C u₀=0 := by rw [he,hb0]; ext p s; simp [Matrix.vecMulVec_apply]
    rw [hC0] at hCu₀
    exact hi (by rw [← hCu₀]; simp [MatrixTape.gamma])
  exact ⟨b,hb,he ▸ hCu₀⟩

theorem normal_invariant_conductor_finrank_le_three [IsAlgClosed K]
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N : Matrix (Fin 3) (Fin 3) K) (hN:N≠0)
    (h : T.RestrictedExact (normalTests (K∙N))) (hc:Fintype.card I≤18)
    (eta u₀:Fin 3→K) (heta:eta∉normalRankOneColumns (K∙N))
    (h1:∀ i,T.maskLin eta u₀ i=1)
    (hgen:∀ G : Finset I,∀ i∈G,(T.U i).mulVec eta∈fullColumnsOf (activeU T G) →
      ∀ x,(T.U i).mulVec x∈fullColumnsOf (activeU T G))
    (hinv:DiagInvariant (T.maskForm eta) (T.conductorD eta)) :
    Module.finrank K (T.conductorD eta)≤3 := by
  classical
  obtain ⟨p,q,hpq⟩:∃ p q,N p q≠0 := by
    by_contra! h
    apply hN
    ext p q
    exact h p q
  let r : Fin 3→K:=fun q=>N p q
  have hr:r≠0 := fun he=>hpq (congrFun he q)
  let L:=rowOnlyBank (P:=Fin 3) (K∙r)
  let E:=L.map T.gammaLin
  have heta0:eta≠0 := fun he=>heta (he.symm ▸ (normalRankOneColumns (K∙N)).zero_mem)
  have hD : T.conductorD eta≤E := by
    apply invariant_le_of_class_le_literal _ _ _ hinv
    intro i d hd hm
    by_cases h0:d=0
    · exact h0.symm ▸ E.zero_mem
    obtain ⟨j,hj⟩:=exists_nonzero_coord h0
    have hcl : ∀ k,d k≠0→T.maskForm eta k=T.maskForm eta j := by
      intro k hk
      have hk' : T.maskForm eta k=T.maskForm eta i := by
        by_contra hn
        exact hk (by simpa [classMask,hn] using (congrFun hm k).symm)
      have hj' : T.maskForm eta j=T.maskForm eta i := by
        by_contra hn
        exact hj (by simpa [classMask,hn] using (congrFun hm j).symm)
      exact hk'.trans hj'.symm
    obtain ⟨b,hb,hrep⟩:=h.normal_stationary_rep_outer N hN eta heta u₀ h1 d hd j hj
      (fun k hk u=>LinearMap.congr_fun (hcl k hk) u)
    let a:=(T.U j).mulVec eta
    have ha:a≠0 := by
      have hh := h1 j
      rw [T.maskLin_dot] at hh
      intro he
      change dotProduct u₀ a=1 at hh
      rw [he,dotProduct_zero] at hh
      exact zero_ne_one hh
    let C:=Matrix.vecMulVec a b
    let G:=activeSlice T C
    have hG : supported T G (K∙C) := by
      intro M hM k hk
      obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hM
      have hz:T.gamma C k=0 := by
        by_contra hn
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      have hh:=congrFun (T.gammaLin.map_smul c C) k
      change T.gamma (c • C) k=c*T.gamma C k at hh
      rw [hh,hz,mul_zero]
    have heval : ∀ k∈G,(T.U k).mulVec eta=a := by
      intro k hk
      have hdk:d k≠0 := by
        have hh: T.gamma C k≠0 := (Finset.mem_filter.mp hk).2
        rwa [hrep] at hh
      funext s
      have hh:=LinearMap.congr_fun (hcl k hdk) (Pi.single s (1:K))
      change T.maskLin eta (Pi.single s 1) k=T.maskLin eta (Pi.single s 1) j at hh
      rw [T.maskLin_dot,T.maskLin_dot,single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
      exact hh
    obtain ⟨n,hn⟩:=normal_stationary_row_from_support N hN h hc eta a b heta0 ha hb G hG heval (hgen G)
    have hnp:n p≠0 := by
      intro hz
      exact hpq (by rw [hn,Matrix.vecMulVec_apply,hz,zero_mul])
    have hbr:b∈K∙r := by
      refine Submodule.mem_span_singleton.mpr ⟨(n p)⁻¹,?_⟩
      funext q'
      change (n p)⁻¹*N p q'=b q'
      rw [hn,Matrix.vecMulVec_apply,← mul_assoc,inv_mul_cancel₀ hnp,one_mul]
    have hC:C∈L := by
      intro p'
      exact (K∙r).smul_mem (a p') hbr
    exact ⟨C,hC,hrep⟩
  have hbound:Module.finrank K E≤Module.finrank K L := Submodule.finrank_map_le _ _
  have hL : Module.finrank K L=3 := by
    rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]
  exact (Submodule.finrank_mono hD).trans (hbound.trans_eq hL)

#print axioms invariant_le_of_class_le_literal
#print axioms normal_invariant_conductor_finrank_le_three
end M3Foundation
