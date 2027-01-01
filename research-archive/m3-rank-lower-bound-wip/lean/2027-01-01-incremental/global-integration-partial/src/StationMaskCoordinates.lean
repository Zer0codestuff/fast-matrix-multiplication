import FullSplitTwoFull
import StationCouplingInfinity
import NativeMatchedGauge

/-! Lift the three independent masks to a literal physical dual
coordinate basis. The chart acts on evaluation vectors only; native
physical gauge transport is a separate exact theorem. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem exact_maskLin_injective_fin3
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0) : Function.Injective (T.maskLin eta) := by
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord heta
  intro u v he
  have he':outerColumnLin eta u=outerColumnLin eta v:=h.alphaLin_injective he
  funext p
  have hh:eta q*u p=eta q*v p:=congrFun (congrFun he' q) p
  exact mul_left_cancel₀ hq hh

theorem mask_chain_physical_chart
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0)
    (m0 m1 m2:T.maskSpace eta) (hspan:K∙m0⊔K∙m1⊔K∙m2=⊤) :
    ∃ (u:Fin 3→Fin 3→K) (A:(Fin 3→K)≃ₗ[K](Fin 3→K)),
      LinearIndependent K u ∧
      (∀ j,T.maskLin eta (u j)=![m0.val,-m1.val,m2.val] j)∧
      (∀ x j,A.symm x j=dotProduct (u j) x) := by
  let M:=T.maskSpace eta
  let e:(Fin 3→K)≃ₗ[K]M:=LinearEquiv.ofInjective (T.maskLin eta) (exact_maskLin_injective_fin3 T h eta heta)
  let m:Fin 3→M:=![m0,-m1,m2]
  let S:=Submodule.span K (Set.range m)
  have hs0:m0∈S:=Submodule.subset_span ⟨0,rfl⟩
  have hs1:m1∈S:=by
    have hh:-m1∈S:=Submodule.subset_span ⟨1,rfl⟩
    simpa only [neg_neg] using S.neg_mem hh
  have hs2:m2∈S:=Submodule.subset_span ⟨2,rfl⟩
  have hS:S=⊤ := by
    have hh:K∙m0⊔K∙m1⊔K∙m2≤S:=sup_le (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hs0)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hs1))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hs2)
    rw [hspan] at hh
    exact top_le_iff.mp hh
  have hm:LinearIndependent K m:=by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card (Fin 3)=Module.finrank K S
    rw [hS,finrank_top]
    exact (h.finrank_maskSpace eta heta).symm
  let u:Fin 3→Fin 3→K:=fun j=>e.symm (m j)
  have hu:LinearIndependent K u:=hm.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
  let B:MatThree K:=Matrix.of u
  have hB:B.rank=3:=by
    rw [←Matrix.finrank_span_range_row]
    change Module.finrank K (Submodule.span K (Set.range u))=3
    rw [finrank_span_eq_card hu,Fintype.card_fin]
  have hdet:=full_rank_three_det_ne_zero B hB
  have hinj:Function.Injective B.mulVecLin:=Matrix.mulVec_injective_of_det_ne_zero hdet
  have hsurj:Function.Surjective B.mulVecLin:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hinj
  let A:=(LinearEquiv.ofBijective B.mulVecLin ⟨hinj,hsurj⟩).symm
  refine ⟨u,A,hu,?_,?_⟩
  · intro j
    have hh:=congrArg Subtype.val (e.apply_symm_apply (m j))
    change T.maskLin eta (u j)=(m j).val at hh
    rw [hh]
    fin_cases j <;> rfl
  · intro x j
    rfl

theorem mask_chain_physical_veronese
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (u:Fin 3→Fin 3→K) (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (m0 m1 m2:T.maskSpace eta)
    (hu:∀ j,T.maskLin eta (u j)=![m0.val,-m1.val,m2.val] j)
    (hA:∀ x j,A.symm x j=dotProduct (u j) x)
    (d0 d1:I→K)
    (hver:∀ i,d0 i≠0∨d1 i≠0→∃ c:K,c≠0∧m0.val i=c*d1 i^2∧
      m1.val i= -c*d0 i*d1 i∧m2.val i=c*d0 i^2) :
    ∀ i,d0 i≠0∨d1 i≠0→∃ c:K,c≠0∧
      (T.U i).mulVec eta=c • A (binaryQuadratic (d1 i) (d0 i)) := by
  intro i hi
  obtain ⟨c,hc,h0,h1,h2⟩:=hver i hi
  refine ⟨c,hc,?_⟩
  apply A.symm.injective
  rw [map_smul,A.symm_apply_apply]
  funext j
  rw [hA,←T.maskLin_dot,hu]
  fin_cases j <;> simp [binaryQuadratic,h0,h1,h2] <;> ring

set_option pp.fullNames true
#print axioms exact_maskLin_injective_fin3
#print axioms mask_chain_physical_chart
#print axioms mask_chain_physical_veronese
end M3Integration
