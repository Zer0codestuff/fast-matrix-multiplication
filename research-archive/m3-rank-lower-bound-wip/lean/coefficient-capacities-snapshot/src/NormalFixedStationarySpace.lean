import NormalStationaryPartition
import NormalStationaryInvariant
/-! When E=D, the physical stationary space is determined only by the
literal support classes, hence survives a generic normalized mask change. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [Fintype I]

noncomputable def physicalClassSection (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (p:I→(Fin 3→K)→ₗ[K]K) (i:I) :Submodule K (Matrix (Fin 3) (Fin 3) K):=
  (Submodule.pi (maskClassSet p (p i))ᶜ (fun _=>⊥)).comap T.gammaLin

@[simp] theorem physicalClassSection_mem (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (p:I→(Fin 3→K)→ₗ[K]K) (i:I) (C:Matrix (Fin 3) (Fin 3) K):
    C∈physicalClassSection T p i ↔∀ j,p j≠p i→T.gamma C j=0:=by
  simp [physicalClassSection,Submodule.mem_pi,maskClassSet]
  rfl

noncomputable def physicalClassSpan (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (p:I→(Fin 3→K)→ₗ[K]K):Submodule K (Matrix (Fin 3) (Fin 3) K):=
  ⨆ i,physicalClassSection T p i

theorem normal_stationary_invariance
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (heq:T.conductorD eta=T.conductorE eta) : DiagInvariant (T.maskForm eta) (T.conductorD eta) := by
  intro u d hd
  rw [heq]
  apply Submodule.subset_span
  exact ⟨T.maskLin eta u,⟨u,rfl⟩,d,hd,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem physicalE_eq_classSpan
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hi:Function.Injective T.gammaLin) (hOne:1∈T.maskSpace eta)
    (heq:T.conductorD eta=T.conductorE eta) :
    T.physicalE eta=physicalClassSpan T (T.maskForm eta) := by
  classical
  let p:=T.maskForm eta
  let S:=physicalClassSpan T p
  have hinv:=normal_stationary_invariance T eta heq
  apply le_antisymm
  · intro C hC
    have hD:T.gamma C∈T.conductorD eta:=by rw [heq]; exact hC
    have hout:T.conductorD eta≤S.map T.gammaLin:=by
      apply invariant_le_of_class_le_literal p _ _ hinv
      intro i d hd hm
      have hdtest:d∈T.testCode:=by
        have hh:=hd 1 hOne
        simpa using hh
      obtain ⟨C',hC'⟩:=hdtest
      have hS':C'∈S:=by
        apply Submodule.mem_iSup_of_mem i
        apply (physicalClassSection_mem T p i C').mpr
        intro j hj
        have hh:=congrFun hm j
        rw [classMask,if_neg hj] at hh
        exact (congrFun hC' j).trans hh.symm
      exact ⟨C',hS',hC'⟩
    obtain ⟨C',hC',he⟩:=hout hD
    exact hi he ▸ hC'
  · apply iSup_le
    intro i C hC
    change T.gamma C∈T.conductorE eta
    rw [← heq]
    intro m hm
    obtain ⟨u,rfl⟩:=hm
    have hform:T.maskLin eta u*T.gamma C=p i u • T.gamma C:=by
      funext j
      change p j u*T.gamma C j=p i u*T.gamma C j
      by_cases hj:p j=p i
      · rw [hj]
      · rw [(physicalClassSection_mem T p i C).mp hC j hj,mul_zero,mul_zero]
    rw [hform]
    exact T.testCode.smul_mem _ ⟨C,rfl⟩

theorem physicalClassSpan_eq_of_class_and_zero
    (T R:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (p q:I→(Fin 3→K)→ₗ[K]K)
    (hclass:∀ i j,p i=p j↔q i=q j)
    (hzero:∀ C i,T.gamma C i=0↔R.gamma C i=0) :
    physicalClassSpan T p=physicalClassSpan R q := by
  unfold physicalClassSpan
  congr 1
  funext i
  ext C
  rw [physicalClassSection_mem,physicalClassSection_mem]
  constructor
  · intro h j hj
    exact (hzero C j).mp (h j (fun he=>hj ((hclass j i).mp he)))
  · intro h j hj
    exact (hzero C j).mpr (h j (fun he=>hj ((hclass j i).mpr he)))

#print axioms normal_stationary_invariance
#print axioms physicalE_eq_classSpan
#print axioms physicalClassSpan_eq_of_class_and_zero
end M3Foundation
