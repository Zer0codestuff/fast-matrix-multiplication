import CriticalThreeFourMDS
import SmallQuadricNet
import Mathlib.LinearAlgebra.Quotient.Basic
/-! Quotient one projective second-factor node from a critical 3×4
rank-one bank. The remaining bank is MDS3×3 of span rank exactly five. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K J : Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

def selectedSpan {X : Type*} [AddCommGroup X] [Module K X] (a : J→X) (H : Finset J) : Submodule K X :=
    Submodule.span K (Set.range fun j:{j // j∈H}=>a j.val)

theorem selectedSpan_map_index {J' X : Type*} [DecidableEq J'] [AddCommGroup X] [Module K X]
    (a : J→X) (f : J' ↪ J) (H : Finset J') :
    selectedSpan (K:=K) (fun j=>a (f j)) H=selectedSpan (K:=K) a (H.map f) := by
  unfold selectedSpan
  congr 1
  ext x; constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨f j.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩
  · rintro ⟨j,rfl⟩
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp j.property
    exact ⟨⟨i,hi⟩,congrArg a he⟩

theorem selectedSpan_map_linear {X Y : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (a:J→X) (f:X→ₗ[K] Y) (H:Finset J) :
    (selectedSpan (K:=K) a H).map f=selectedSpan (K:=K) (fun j=>f (a j)) H := by
  rw [selectedSpan,Submodule.map_span]
  congr 1
  ext x; constructor
  · rintro ⟨y,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨a j.val,⟨j,rfl⟩,rfl⟩

theorem selectedSpan_insert {X : Type*} [AddCommGroup X] [Module K X]
    (a:J→X) (j:J) (H:Finset J) :
    selectedSpan (K:=K) a (insert j H)=K∙a j⊔selectedSpan (K:=K) a H := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    rcases Finset.mem_insert.mp i.property with hi|hi
    · change a i.val ∈ K∙a j⊔selectedSpan (K:=K) a H
      rw [hi]; exact (show K∙a j≤K∙a j⊔selectedSpan (K:=K) a H from le_sup_left) (Submodule.mem_span_singleton_self _)
    · exact (show selectedSpan (K:=K) a H≤K∙a j⊔selectedSpan (K:=K) a H from le_sup_right) (Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩)
  · apply sup_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨j,by simp⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact Submodule.subset_span ⟨⟨i.val,Finset.mem_insert_of_mem i.property⟩,rfl⟩

theorem quotient_four_by_line (b : Fin 4→K) (hb : b≠0) :
    ∃ q : (Fin 4→K)→ₗ[K](Fin 3→K),q.ker=K∙b := by
  classical
  let L : Submodule K (Fin 4→K) := K∙b
  have hL : Module.finrank K L=1 := finrank_span_singleton hb
  have hd := Submodule.finrank_quotient_add_finrank L
  rw [hL,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  let e : ((Fin 4→K)⧸L)≃ₗ[K](Fin 3→K) := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]; omega)
  refine ⟨e.toLinearMap.comp L.mkQ,?_⟩
  ext x
  change e (L.mkQ x)=0↔x∈L
  constructor
  · intro hx
    have he : L.mkQ x=0 := e.injective (by simpa using hx)
    have hm : x∈L.mkQ.ker := he
    rwa [Submodule.ker_mkQ] at hm
  · intro hx
    have hm : x∈L.mkQ.ker := by rwa [Submodule.ker_mkQ]
    rw [LinearMap.mem_ker.mp hm,map_zero]

theorem projected_MDS_three (b:J→Fin 4→K) (j0:J)
    (hb:∀ j,b j≠0)
    (hbRank:∀ H:Finset J,min 4 H.card≤Module.finrank K (selectedSpan (K:=K) b H))
    (q : (Fin 4→K)→ₗ[K](Fin 3→K)) (hq:q.ker=K∙b j0) :
    ∀ H:Finset {j // j≠j0}, min 3 H.card≤Module.finrank K
      (selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) H) := by
  classical
  let f : {j // j≠j0}↪J := ⟨Subtype.val,Subtype.val_injective⟩
  have hsmall (H:Finset {j // j≠j0}) (hH:H.card≤3) : H.card≤Module.finrank K
      (selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) H) := by
    let G:=H.map f
    let B:=selectedSpan (K:=K) b G
    let P:=selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) H
    have hcard:G.card=H.card := Finset.card_map _
    have hj0:j0∉G := by intro hh; obtain ⟨j,_,he⟩:=Finset.mem_map.mp hh; exact j.property he
    have hP : P=B.map q := by
      change selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) H=(selectedSpan (K:=K) b G).map q
      rw [selectedSpan_map_linear,←selectedSpan_map_index _ f H]
      rfl
    have hG := hbRank (insert j0 G)
    rw [Finset.card_insert_of_notMem hj0,hcard,Nat.min_eq_right (by omega:H.card+1≤4),selectedSpan_insert] at hG
    have hT : K∙b j0⊔B≤P.comap q := by
      apply sup_le
      · rw [← hq]
        intro x hx
        change q x∈P
        rw [show q x=0 from hx]
        exact P.zero_mem
      · intro x hx
        change q x∈P
        rw [hP]
        exact ⟨x,hx,rfl⟩
    have ht := Submodule.finrank_mono hT
    have hcap := finrank_preimage_bound q P
    rw [hq,finrank_span_singleton (hb j0)] at hcap
    change H.card+1≤Module.finrank K (K∙b j0⊔B : Submodule K (Fin 4→K)) at hG
    change H.card≤Module.finrank K P
    omega
  intro H
  by_cases hh:H.card≤3
  · rw [Nat.min_eq_right hh]
    exact hsmall H hh
  · obtain ⟨G,hG,hG3⟩:=Finset.exists_subset_card_eq (by omega:3≤H.card)
    have he := hsmall G (by omega)
    rw [hG3] at he
    have hle : selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) G≤selectedSpan (K:=K) (fun j:{j // j≠j0}=>q (b j.val)) H := by
      apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      exact Submodule.subset_span ⟨⟨i.val,hG i.property⟩,rfl⟩
    exact le_trans (Nat.min_le_left _ _) (le_trans he (Submodule.finrank_mono hle))

#print axioms quotient_four_by_line
#print axioms projected_MDS_three
end M3Integration
