import LowConicMoments
import DyadMDS
import Mathlib.LinearAlgebra.Vandermonde

/-! Any at-most-three distinct affine Veronese nodes are linearly
independent. Explicit Vandermonde restriction; no geometric axiom. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K J:Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem affineQuad_small_independent (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (t:J→K) (ht:Function.Injective t) (hJ:Fintype.card J≤3) :
    LinearIndependent K (fun j=>A (affineQuad (t j))) := by
  classical
  let n:=Fintype.card J
  let e:J≃Fin n:=Fintype.equivFin J
  let x:Fin n→K:=t ∘ e.symm
  have hx:Function.Injective x:=ht.comp e.symm.injective
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  let d:Fin n→K:=c ∘ e.symm
  have hsum: (∑ i:J,c i • affineQuad (t i))=0 := by
    have hh:=congrArg A.symm hc
    simpa [map_sum,map_smul] using hh
  have he (k:Fin n):∑ i:Fin n,d i*(x i)^k.val=0 := by
    let p:Fin 3:=⟨k.val,by have hk:=k.isLt;change n≤3 at hJ;omega⟩
    have hp:=congrFun hsum p
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,affineQuad,Pi.zero_apply] at hp
    have hh:=Fintype.sum_equiv e (fun i:J=>c i*(t i)^k.val) (fun i:Fin n=>d i*(x i)^k.val) (by intro i;simp [d,x])
    rw [←hh]
    exact hp
  have hd:=Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx he
  have hj:=congrFun hd (e j)
  simpa [d] using hj

theorem affineQuad_min_rank (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (t:J→K) (ht:Function.Injective t) (H:Finset J) :
    min 3 H.card≤Module.finrank K (Submodule.span K (Set.range fun j:{j // j∈H}=>A (affineQuad (t j.val)))) := by
  classical
  by_cases h:H.card≤3
  · have hli:=affineQuad_small_independent A (fun j:{j // j∈H}=>t j.val)
      (ht.comp Subtype.val_injective) (by rwa [Fintype.card_coe])
    rw [finrank_span_eq_card hli,Fintype.card_coe,Nat.min_eq_right h]
  · obtain ⟨G,hG,hG3⟩:=Finset.exists_subset_card_eq (by omega:3≤H.card)
    have hli:=affineQuad_small_independent A (fun j:{j // j∈G}=>t j.val)
      (ht.comp Subtype.val_injective) (by rw [Fintype.card_coe,hG3])
    have hle:Submodule.span K (Set.range fun j:{j // j∈G}=>A (affineQuad (t j.val)))≤
        Submodule.span K (Set.range fun j:{j // j∈H}=>A (affineQuad (t j.val))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span ⟨⟨j.val,hG j.property⟩,rfl⟩
    have hh:=Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli,Fintype.card_coe,hG3] at hh
    exact (Nat.min_le_left _ _).trans hh

theorem affineQuad_nonzero (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) (t:K) : A (affineQuad t)≠0 := by
  intro h
  have h0:=congrFun (A.injective (h.trans (map_zero A).symm)) 0
  simpa [affineQuad] using h0

#print axioms affineQuad_small_independent
#print axioms affineQuad_min_rank
end M3Integration
