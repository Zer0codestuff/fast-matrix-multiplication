import NormalizedMask
/-! Reciprocity, compatibility, and the physical-map identities of the
conductor argument. Representative existence is separate from these exact
identities. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] {P Q S I : Type*}
variable [Fintype I] [Fintype P] [Fintype Q] [Fintype S]

theorem outerColumnLin_apply (eta : Q → K) (u : P → K) :
    outerColumnLin eta u = Matrix.vecMulVec eta u := rfl

/-- Reciprocity for an arbitrary conductor representative. -/
theorem MatrixTape.BrentExact.conductor_reciprocity
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) (d : I → K)
    (C : (P → K) → Matrix P S K)
    (hC : ∀ u i, T.gamma (C u) i = T.maskLin eta u i * d i)
    (u v : P → K) :
    Matrix.vecMul v (C u) = Matrix.vecMul u (C v) := by
  have he : outerColumnLin eta v * C u = outerColumnLin eta u * C v := by
    rw [← h.mul_cycleAC (outerColumnLin eta v) (C u),
      ← h.mul_cycleAC (outerColumnLin eta u) (C v)]
    apply Finset.sum_congr rfl
    intro i hi
    have hv : T.alpha (outerColumnLin eta v) i = T.maskLin eta v i := rfl
    have hu : T.alpha (outerColumnLin eta u) i = T.maskLin eta u i := rfl
    rw [hC, hC, hv, hu]
    congr 1
    ring
  rw [outerColumnLin_apply,outerColumnLin_apply,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul] at he
  obtain ⟨q,hq⟩ := M3Pointcap.exists_nonzero_coord heta
  funext s
  have hh := congrArg (fun M : Matrix Q S K => M q s) he
  exact mul_left_cancel₀ hq hh

/-- Compatibility of two conductor representatives. -/
theorem MatrixTape.BrentExact.conductor_compatibility
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (d z : I → K)
    (C : (P → K) → Matrix P S K) (B : (P → K) → Matrix S Q K)
    (hC : ∀ u i, T.gamma (C u) i = T.maskLin eta u i * d i)
    (hB : ∀ u i, T.beta (B u) i = T.maskLin eta u i * z i)
    (u v : P → K) :
    C u * B v = C v * B u := by
  rw [← h.mul_cycleCB (C u) (B v), ← h.mul_cycleCB (C v) (B u)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hB,hC,hB,hC]
  congr 1
  ring

theorem MatrixTape.BrentExact.conductor_symmetrizer
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) (d z : I → K)
    (C : (P → K) → Matrix P S K) (B : (P → K) → Matrix S Q K)
    (hC : ∀ u i, T.gamma (C u) i = T.maskLin eta u i * d i)
    (hB : ∀ u i, T.beta (B u) i = T.maskLin eta u i * z i)
    (u v w : P → K) :
    Matrix.vecMul u (C w * B v) = Matrix.vecMul v (C w * B u) := by
  rw [← Matrix.vecMul_vecMul, h.conductor_reciprocity eta heta d C hC w u,
    Matrix.vecMul_vecMul, h.conductor_compatibility eta d z C B hC hB u v,
    ← Matrix.vecMul_vecMul, h.conductor_reciprocity eta heta d C hC v w,
    Matrix.vecMul_vecMul]

/-- Linear maps from matrices agree when tested on outer matrices. -/
theorem linearMap_ext_outer {X : Type*} [AddCommGroup X] [Module K X]
    (f g : Matrix S P K →ₗ[K] X)
    (h : ∀ a : S → K, ∀ v : P → K, f (Matrix.vecMulVec a v) = g (Matrix.vecMulVec a v)) :
    f = g := by
  classical
  apply LinearMap.ext
  intro T
  have he : T = ∑ s, ∑ p, T s p •
      Matrix.vecMulVec (Pi.single s (1 : K)) (Pi.single p (1 : K)) := by
    ext s p
    simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.single_apply, mul_ite, ite_mul]
  rw [he]
  simp_rw [map_sum,map_smul,h]

/-- Trace pairing as a linear form on the opposite physical matrix space. -/
def tracePairLin (C : Matrix P S K) : Matrix S P K →ₗ[K] K where
  toFun := fun T => ∑ p, ∑ s, C p s * T s p
  map_add' A B := by
    simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a T := by
    simp [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

/-- Rank-one linear map T ↦ trace(C T) times a prescribed output column. -/
def physicalRankMap (C : Matrix P S K) (theta : Q → K) :
    Matrix S P K →ₗ[K] (Q → K) where
  toFun := fun T => tracePairLin C T • theta
  map_add' A B := by simp [map_add,add_smul]
  map_smul' a T := by simp [map_smul,smul_eq_mul,smul_smul]

theorem tracePairLin_outer (C : Matrix P S K) (a : S → K) (v : P → K) :
    tracePairLin C (Matrix.vecMulVec a v) = dotProduct (Matrix.vecMul v C) a := by
  change (∑ p, ∑ s, C p s * (a s * v p)) = _
  rw [Finset.sum_comm]
  simp only [dotProduct, Matrix.vecMul, Finset.sum_mul]
  congr 1
  funext s
  congr 1
  funext p
  ring

/-- The coefficient linear map Q_i(T) = V_i T U_i eta. -/
def MatrixTape.physicalQ (T : MatrixTape K P Q S I) (eta : Q → K) (i : I) :
    Matrix S P K →ₗ[K] (Q → K) where
  toFun := fun X => (T.V i * X * T.U i).mulVec eta
  map_add' A B := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec]
  map_smul' a X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec]

theorem MatrixTape.physicalQ_outer
    (T : MatrixTape K P Q S I) (eta : Q → K) (i : I)
    (a : S → K) (v : P → K) :
    T.physicalQ eta i (Matrix.vecMulVec a v) =
      T.maskLin eta v i • (T.V i).mulVec a := by
  change (T.V i * Matrix.vecMulVec a v * T.U i).mulVec eta = _
  rw [← Matrix.mulVec_mulVec eta (T.V i * Matrix.vecMulVec a v) (T.U i),
    ← Matrix.mulVec_mulVec ((T.U i).mulVec eta) (T.V i) (Matrix.vecMulVec a v),
    Matrix.vecMulVec_mulVec]
  rw [T.maskLin_dot]
  simp [Matrix.mulVec_smul]

/-- Native physical-map identity for eta and an arbitrary test C. -/
theorem MatrixTape.BrentExact.physicalQ_sum_gamma
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (C : Matrix P S K) :
    (∑ i, T.gamma C i • T.physicalQ eta i) = physicalRankMap C eta := by
  classical
  apply linearMap_ext_outer
  intro a v
  have he := congrArg (fun M : Matrix Q S K => M.mulVec a)
    (h.mul_cycleAC (outerColumnLin eta v) C)
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec] at he
  have hm : ∀ i, T.alpha (outerColumnLin eta v) i = T.maskLin eta v i := fun _ => rfl
  simp_rw [hm] at he
  have hr : physicalRankMap C eta (Matrix.vecMulVec a v) =
      dotProduct (Matrix.vecMul v C) a • eta := by
    change tracePairLin C (Matrix.vecMulVec a v) • eta = _
    rw [tracePairLin_outer]
  rw [hr]
  simp_rw [LinearMap.sum_apply,LinearMap.smul_apply,T.physicalQ_outer,smul_smul]
  rw [he,outerColumnLin_apply,Matrix.vecMulVec_mul,Matrix.vecMulVec_mulVec]
  simp

/-- Native physical-map identity for any theta, for a conductor word. -/
theorem MatrixTape.BrentExact.physicalQ_sum_conductor
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) (d : I → K)
    (C : (P → K) → Matrix P S K)
    (hC : ∀ u i, T.gamma (C u) i = T.maskLin eta u i * d i)
    (theta : Q → K) (u : P → K) :
    (∑ i, (d i * T.alpha (outerColumnLin theta u) i) • T.physicalQ eta i) =
      physicalRankMap (C u) theta := by
  classical
  apply linearMap_ext_outer
  intro a v
  have he := congrArg (fun M : Matrix Q S K => M.mulVec a)
    (h.mul_cycleAC (outerColumnLin theta u) (C v))
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec] at he
  simp_rw [hC] at he
  have hr : physicalRankMap (C u) theta (Matrix.vecMulVec a v) =
      dotProduct (Matrix.vecMul v (C u)) a • theta := by
    change tracePairLin (C u) (Matrix.vecMulVec a v) • theta = _
    rw [tracePairLin_outer]
  rw [hr]
  simp_rw [LinearMap.sum_apply,LinearMap.smul_apply,T.physicalQ_outer,smul_smul]
  have hsum : (∑ i, (d i * T.alpha (outerColumnLin theta u) i *
      T.maskLin eta v i) • (T.V i).mulVec a) =
        ∑ i, (T.maskLin eta v i * d i * T.alpha (outerColumnLin theta u) i) •
          (T.V i).mulVec a := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [hsum,he,outerColumnLin_apply,Matrix.vecMulVec_mul,Matrix.vecMulVec_mulVec,
    h.conductor_reciprocity eta heta d C hC]
  simp

#print axioms MatrixTape.BrentExact.conductor_reciprocity
#print axioms MatrixTape.BrentExact.conductor_compatibility
#print axioms MatrixTape.BrentExact.conductor_symmetrizer
#print axioms linearMap_ext_outer
#print axioms tracePairLin_outer
#print axioms MatrixTape.physicalQ_outer
#print axioms MatrixTape.BrentExact.physicalQ_sum_gamma
#print axioms MatrixTape.BrentExact.physicalQ_sum_conductor
end M3Foundation
