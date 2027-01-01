import VandermondeMoments
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Three distinct ordinary nodes force the independent short
response restrictions to share an output line. An injective
endpoint would produce three independent generalized eigenvectors
in a space of dimension at most two, by three moments. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped BigOperators
variable {F X Y:Type*} [Field F] [AddCommGroup X] [Module F X] [Module.Finite F X]
    [AddCommGroup Y] [Module F Y]

theorem three_node_endpoint_not_injective (A B:X→ₗ[F]Y)
    (hDim:Module.finrank F X≤2)
    (t:Fin 3→F) (ht:Function.Injective t) (x:Fin 3→X)
    (hx:∀j,x j≠0) (hRel:∀j,B (x j)=t j • A (x j)):
    ¬Function.Injective A := by
  intro hA
  have hLI:LinearIndependent F x:=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    let v:Fin 3→X:=fun j=>c j • x j
    have h0:∑j:Fin 3,(t j)^0 • v j=0:=by simpa [v] using hc
    have hStep(k:Nat)(hk:∑j:Fin 3,(t j)^k • v j=0):
        ∑j:Fin 3,(t j)^(k+1) • v j=0:=by
      apply hA
      rw [map_zero,map_sum]
      have hh:=congrArg B hk
      simp only [map_sum,map_smul,map_zero,v,hRel,smul_smul] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro j hj
      simp only [v,map_smul,smul_smul,pow_succ]
      congr 1
      ring
    have h1:=hStep 0 h0
    have h2:=hStep 1 h1
    have hM(k:Fin 3):∑j:Fin 3,(t j)^k.val • v j=0:=by
      fin_cases k <;> assumption
    intro j
    exact (smul_eq_zero.mp (vector_moments_zero t ht v hM j)).resolve_right (hx j)
  have hh:=hLI.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  omega

theorem noninjective_endpoint_range_le_one (A:X→ₗ[F]Y)
    (hDim:Module.finrank F X≤2) (hA:¬Function.Injective A):
    Module.finrank F A.range≤1 := by
  have hk:A.ker≠⊥:=fun h=>hA (LinearMap.ker_eq_bot.mp h)
  have hpos:0<Module.finrank F A.ker:=Nat.pos_of_ne_zero (fun hz=>hk (Submodule.finrank_eq_zero.mp hz))
  have hd:=A.finrank_range_add_finrank_ker
  omega

theorem independent_short_restrictions_common_output (A B:X→ₗ[F]Y)
    (hDim:Module.finrank F X≤2)
    (hJoint:∀x,A x=0→B x=0→x=0)
    (t:Fin 3→F) (ht:Function.Injective t) (x:Fin 3→X)
    (hx:∀j,x j≠0) (hRel:∀j,B (x j)=t j • A (x j)):
    ∃v:Y,v≠0∧A.range=F∙v∧B.range=F∙v := by
  have hAnz(j:Fin 3):A (x j)≠0:=by
    intro hz
    exact hx j (hJoint _ hz (by rw [hRel,hz,smul_zero]))
  have hA:=three_node_endpoint_not_injective A B hDim t ht x hx hRel
  have hB:¬Function.Injective B:=by
    intro hinj
    have htn(j:Fin 3):t j≠0:=by
      intro hz
      have hh:B (x j)=0:=by rw [hRel,hz,zero_smul]
      exact hx j (hinj (hh.trans (map_zero B).symm))
    have ht':Function.Injective (fun j=>(t j)⁻¹):=fun j k he=>ht (inv_injective he)
    have hRel'(j:Fin 3):A (x j)=(t j)⁻¹ • B (x j):=by
      rw [hRel,smul_smul,inv_mul_cancel₀ (htn j),one_smul]
    exact (three_node_endpoint_not_injective B A hDim _ ht' x hx hRel') hinj
  have hAr:=noninjective_endpoint_range_le_one A hDim hA
  have hBr:=noninjective_endpoint_range_le_one B hDim hB
  obtain ⟨j,hj⟩:∃j:Fin 3,t j≠0:=by
    by_contra! h
    exact (by decide:(0:Fin 3)≠1) (ht ((h 0).trans (h 1).symm))
  let v:=A (x j)
  have hv:v≠0:=hAnz j
  have hvA:v∈A.range:=⟨x j,rfl⟩
  have hvB:v∈B.range:=by
    refine ⟨(t j)⁻¹ • x j,?_⟩
    rw [map_smul,hRel,smul_smul,inv_mul_cancel₀ hj,one_smul]
  refine ⟨v,hv,?_,?_⟩
  · symm
    exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvA)
      (by rw [finrank_span_singleton hv];exact hAr)
  · symm
    exact Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvB)
      (by rw [finrank_span_singleton hv];exact hBr)

set_option pp.fullNames true
#print axioms three_node_endpoint_not_injective
#print axioms noninjective_endpoint_range_le_one
#print axioms independent_short_restrictions_common_output
end M3Integration
