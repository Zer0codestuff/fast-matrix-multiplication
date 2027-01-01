import ChartMatrixTransport
/-! Pull back a literal trilinear form through physical coordinate
charts; pointwise slot symmetry becomes entrywise matrix symmetry. -/
open scoped BigOperators
namespace M3Foundation
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup S] [Module K S] [FiniteDimensional K V] [FiniteDimensional K S]

abbrev CubicNet (K V S : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup S] [Module K S] := V→ₗ[K] V→ₗ[K] S→ₗ[K] K

noncomputable def chartQuadrics (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) : Fin 3→Mat3 K :=
    fun a u v=>F (eV (Pi.single u 1)) (eV (Pi.single v 1)) (eS (Pi.single a 1))

theorem chart_sum (e : (Fin 3→K)≃ₗ[K] V) (x : V) :
    x=∑ i,(e.symm x i)•e (Pi.single i (1:K)) := by
  apply e.symm.injective
  simp only [map_sum,map_smul,LinearEquiv.symm_apply_apply]
  funext p
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite]

theorem chartQuadrics_symmetric (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) (hF : ∀ u v s,F u v s=F v u s) :
    ∀ a u v,chartQuadrics F eV eS a u v=chartQuadrics F eV eS a v u := by
  intro a u v
  exact hF _ _ _

theorem chartQuadrics_contraction (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) (T : V→ₗ[K] S) (u v w : Fin 3) :
    (∑ a,chartQuadrics F eV eS a u v*chartMatrix eV eS T a w)=
      F (eV (Pi.single u 1)) (eV (Pi.single v 1)) (T (eV (Pi.single w 1))) := by
  have hm (a : Fin 3) : chartMatrix eV eS T a w = (eS.symm (T (eV (Pi.single w 1)))) a := by
    change LinearMap.toMatrix' (chartOperator eV eS T) a w=_
    rw [LinearMap.toMatrix'_apply]
    rfl
  let x := T (eV (Pi.single w 1))
  change (∑ a,chartQuadrics F eV eS a u v*chartMatrix eV eS T a w)=F (eV (Pi.single u 1)) (eV (Pi.single v 1)) x
  have he := congrArg (F (eV (Pi.single u 1)) (eV (Pi.single v 1))) (chart_sum eS x)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hm]
  exact mul_comm _ _

theorem chartQuadrics_symmetrizer (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) (T : V→ₗ[K] S)
    (hT : ∀ u v w,F u v (T w)=F w v (T u)) :
    EntrySymmetrizer (chartQuadrics F eV eS) (chartMatrix eV eS T) := by
  intro u v w
  rw [chartQuadrics_contraction,chartQuadrics_contraction]
  exact hT _ _ _

theorem cubic_zero_extend_first (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (v : V) (s : S) (h : ∀ i,F (eV (Pi.single i (1:K))) v s=0) (u : V) : F u v s=0 := by
  rw [chart_sum eV u]
  simp [h,LinearMap.sum_apply,LinearMap.smul_apply]

theorem cubic_zero_extend_second (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (u : V) (s : S) (h : ∀ i,F u (eV (Pi.single i (1:K))) s=0) (v : V) : F u v s=0 := by
  rw [chart_sum eV v]
  simp [h,LinearMap.sum_apply,LinearMap.smul_apply]

theorem cubic_zero_extend_third (F : CubicNet K V S) (eS : (Fin 3→K)≃ₗ[K] S)
    (u v : V) (h : ∀ i,F u v (eS (Pi.single i (1:K)))=0) (s : S) : F u v s=0 := by
  rw [chart_sum eS s]
  simp [h]

theorem chartQuadrics_radical_nonzero (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) (hc : ∀ u : V,(∀ v s,F u v s=0)→u=0) :
    ∃ a v,chartQuadrics F eV eS a 2 v≠0 := by
  by_contra! hbad
  let u := eV (Pi.single 2 (1:K))
  have he : u=0 := hc u (fun v s=>cubic_zero_extend_third F eS u v
    (fun a=>cubic_zero_extend_second F eV u (eS (Pi.single a 1)) (fun j=>hbad a j) v) s)
  have hz : (Pi.single 2 (1:K) : Fin 3→K)=0 := eV.injective (by simpa [u] using he)
  exact (one_ne_zero : (1:K)≠0) (by simpa using congrFun hz 2)

theorem chartQuadrics_firstTwo_independent (F : CubicNet K V S) (eV : (Fin 3→K)≃ₗ[K] V)
    (eS : (Fin 3→K)≃ₗ[K] S) (hc : ∀ s : S,(∀ u v,F u v s=0)→s=0) :
    ∀ a b : K,(∀ u v,a*chartQuadrics F eV eS 0 u v+b*chartQuadrics F eV eS 1 u v=0)→a=0∧b=0 := by
  intro a b h
  let s := eS (a•Pi.single 0 (1:K)+b•Pi.single 1 1)
  have h0 (u v : Fin 3) : F (eV (Pi.single u 1)) (eV (Pi.single v 1)) s=0 := by
    simpa [s,chartQuadrics,smul_eq_mul] using h u v
  have he : s=0 := hc s (fun u v=>cubic_zero_extend_first F eV v s
    (fun i=>cubic_zero_extend_second F eV (eV (Pi.single i 1)) s (h0 i) v) u)
  have hz : (a•Pi.single 0 (1:K)+b•Pi.single 1 1 : Fin 3→K)=0 := eS.injective (by simpa [s] using he)
  exact ⟨by simpa using congrFun hz 0,by simpa using congrFun hz 1⟩

#print axioms chartQuadrics_symmetrizer
#print axioms chartQuadrics_radical_nonzero
#print axioms chartQuadrics_firstTwo_independent
end M3Foundation
