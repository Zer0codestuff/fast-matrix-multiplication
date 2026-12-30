import NormalGeometry
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Quotient conductor reciprocity: exact defects belong to the literal
normal space. No full-tape identity is asserted on the residual. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

theorem normalTests_detect (N : Submodule K (Matrix Q S K)) (V : Matrix Q S K)
    (h : ∀ B∈normalTests N,traceLinearMap B V=0) : V∈N := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N V).mp
  intro f hf
  obtain ⟨B,hB⟩ := traceLinearMap_surjective f
  rw [← hB]
  apply h
  change traceLinearMap B∈N.dualAnnihilator
  rw [hB]
  exact hf

theorem tracePairLin_trace (A : Matrix P Q K) (B : Matrix Q P K) :
    tracePairLin A B=Matrix.trace (A*B) := rfl

theorem tracePairLin_cycle (B : Matrix S Q K) (A : Matrix Q P K) (C : Matrix P S K) :
    tracePairLin B (A*C)=tracePairLin C (B*A) := by
  rw [tracePairLin_trace,tracePairLin_trace,← Matrix.mul_assoc,Matrix.trace_mul_comm]

theorem MatrixTape.RestrictedExact.dot_native
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (A : Matrix Q P K) (B : Matrix S Q K) (hB : B∈N) (C : Matrix P S K) :
    dotProduct (T.gammaLin C) ((T.alphaLin A)*(T.betaLin B)) = tracePairLin C (B*A) := by
  rw [← h.1 A B hB,map_sum]
  simp only [dotProduct,Pi.mul_apply,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change T.gamma C i * (T.alpha A i * T.beta B i) =
    T.alpha A i * T.beta B i * (tracePairLin C (T.W i))
  change tracePairLin C (T.W i) * _ = _
  ring

theorem MatrixTape.RestrictedExact.cycle_defect
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N))
    (A : Matrix Q P K) (C : Matrix P S K) :
    A*C-(∑ i,(T.gamma C i*T.alpha A i) • T.V i)∈N := by
  apply normalTests_detect N
  intro B hB
  change tracePairLin B (A*C-(∑ i,(T.gamma C i*T.alpha A i) • T.V i))=0
  rw [map_sub,map_sum]
  apply sub_eq_zero.mpr
  rw [tracePairLin_cycle,← h.dot_native A B hB C]
  simp only [dotProduct,Pi.mul_apply,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  change T.gamma C i * (T.alpha A i*T.beta B i) =
    T.gamma C i*T.alpha A i * tracePairLin B (T.V i)
  change _ = T.gamma C i*T.alpha A i*T.beta B i
  ring

theorem MatrixTape.RestrictedExact.conductor_reciprocity
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) (d : I→K)
    (C : (P→K)→Matrix P S K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) (u v : P→K) :
    Matrix.vecMul v (C u)=Matrix.vecMul u (C v) := by
  have heta0 : eta≠0 := fun he=>heta (he.symm ▸ (normalRankOneColumns N).zero_mem)
  have he := N.sub_mem (h.cycle_defect (outerColumnLin eta v) (C u))
    (h.cycle_defect (outerColumnLin eta u) (C v))
  have hs : (∑ i,(T.gamma (C u) i*T.alpha (outerColumnLin eta v) i) • T.V i) =
      ∑ i,(T.gamma (C v) i*T.alpha (outerColumnLin eta u) i) • T.V i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hC,hC]
    change (T.maskLin eta u i*d i*T.maskLin eta v i) • T.V i =
      (T.maskLin eta v i*d i*T.maskLin eta u i) • T.V i
    congr 1
    ring
  rw [hs] at he
  have he' : outerColumnLin eta v*C u-outerColumnLin eta u*C v∈N := by
    convert he using 1
    abel
  rw [outerColumnLin_apply,outerColumnLin_apply,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,
    ← Matrix.vecMulVec_sub] at he'
  have hr : Matrix.vecMul v (C u)-Matrix.vecMul u (C v)=0 := by
    by_contra hn
    apply heta
    exact Submodule.subset_span ⟨_,hn,he'⟩
  exact sub_eq_zero.mp hr

theorem MatrixTape.RestrictedExact.conductor_compatibility
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)}
    (h : T.RestrictedExact N) (eta : Q→K) (d z : I→K)
    (C : (P→K)→Matrix P S K) (B : (P→K)→Matrix S Q K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i)
    (hBN : ∀ u,B u∈N)
    (hB : ∀ u i,T.beta (B u) i=T.maskLin eta u i*z i) (u v : P→K) :
    C u*B v=C v*B u := by
  rw [← h.2 (C u) (B v) (hBN v),← h.2 (C v) (B u) (hBN u)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hB,hC,hB,hC]
  congr 1
  ring

theorem MatrixTape.RestrictedExact.conductor_symmetrizer
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix Q S K)}
    (h : T.RestrictedExact (normalTests N))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) (d z : I→K)
    (C : (P→K)→Matrix P S K) (B : (P→K)→Matrix S Q K)
    (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i)
    (hBN : ∀ u,B u∈normalTests N)
    (hB : ∀ u i,T.beta (B u) i=T.maskLin eta u i*z i) (u v w : P→K) :
    Matrix.vecMul u (C w*B v)=Matrix.vecMul v (C w*B u) := by
  rw [← Matrix.vecMul_vecMul,h.conductor_reciprocity eta heta d C hC w u,
    Matrix.vecMul_vecMul,h.conductor_compatibility eta d z C B hC hBN hB u v,
    ← Matrix.vecMul_vecMul,h.conductor_reciprocity eta heta d C hC v w,
    Matrix.vecMul_vecMul]

#print axioms normalTests_detect
#print axioms MatrixTape.RestrictedExact.cycle_defect
#print axioms MatrixTape.RestrictedExact.conductor_reciprocity
#print axioms MatrixTape.RestrictedExact.conductor_symmetrizer
end M3Foundation
