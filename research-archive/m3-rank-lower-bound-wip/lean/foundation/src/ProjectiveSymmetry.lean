import SecondConductorProjective
/-! Physical projectivity and symmetric gauge from the exact separable
second-conductor factor. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq P] [DecidableEq S]

def symRightSpace (L : Matrix S P K) : Submodule K (Matrix P S K) where
  carrier := {C | (C*L).transpose=C*L}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change (A*L).transpose=A*L at hA
    change (B*L).transpose=B*L at hB
    change ((A+B)*L).transpose=(A+B)*L
    simp [Matrix.add_mul,hA,hB]
  smul_mem' := by
    intro a A hA
    change (A*L).transpose=A*L at hA
    change ((a • A)*L).transpose=(a • A)*L
    simp [Matrix.smul_mul,hA]

theorem MatrixTape.BrentExact.conductor_symmetric_gauge
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta f : Q→K) (heta : eta≠0) (hf : f≠0)
    (z : I→K) (L : Matrix S P K)
    (hB : ∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i) :
    T.physicalE eta≤symRightSpace L := by
  classical
  let E := symRightSpace L
  have hle : T.conductorE eta≤E.map T.gammaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hm,d,hd,rfl⟩
    obtain ⟨u,rfl⟩ := hm
    obtain ⟨C,hC⟩ := T.exists_conductor_rep eta d hd
    have hsym : C u∈E := by
      change (C u*L).transpose=C u*L
      ext p q
      obtain ⟨t,ht⟩ := exists_nonzero_coord hf
      have hh := h.conductor_symmetrizer eta heta d z C (fun v=>Matrix.vecMulVec (L.mulVec v) f)
        hC hB (Pi.single p 1) (Pi.single q 1) u
      simp_rw [Matrix.mul_vecMulVec,Matrix.mulVec_mulVec,Matrix.vecMul_vecMulVec,single_dotProduct,one_mul,Matrix.mulVec_single_one] at hh
      have hh' := congrFun hh t
      change (C u*L) p q*f t=(C u*L) q p*f t at hh'
      exact (mul_right_cancel₀ ht hh').symm
    refine ⟨C u,hsym,?_⟩
    funext i; exact hC u i
  intro C hC
  obtain ⟨C',hC',he⟩ := hle hC
  have he' : C'=C := h.gammaLin_injective he
  rwa [he'] at hC'

theorem MatrixTape.beta_separable_eval (T : MatrixTape K P Q S I)
    (L : Matrix S P K) (u : P→K) (f : Q→K) (i : I) :
    T.beta (Matrix.vecMulVec (L.mulVec u) f) i=
      dotProduct u (L.transpose.mulVec ((T.V i).transpose.mulVec f)) := by
  classical
  change (∑ s,∑ q,(L.mulVec u s*f q)*T.V i q s)=_
  have he : (∑ s,∑ q,(L.mulVec u s*f q)*T.V i q s)=
      dotProduct (L.mulVec u) ((T.V i).transpose.mulVec f) := by
    change (∑ s,∑ q,(L.mulVec u s*f q)*T.V i q s)=
      ∑ s,L.mulVec u s*(∑ q,T.V i q s*f q)
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hss
    apply Finset.sum_congr rfl
    intro q hqq
    ring
  rw [he,dotProduct_comm (L.mulVec u)]
  exact (Matrix.dotProduct_transpose_mulVec L u ((T.V i).transpose.mulVec f)).symm

theorem MatrixTape.projectivity_from_second (T : MatrixTape K P Q S I)
    (eta f : Q→K) (z : I→K) (L : Matrix S P K)
    (hB : ∀ u i,T.beta (Matrix.vecMulVec (L.mulVec u) f) i=T.maskLin eta u i*z i) (i : I) :
    L.transpose.mulVec ((T.V i).transpose.mulVec f)=z i • ((T.U i).mulVec eta) := by
  classical
  funext p
  have hh := hB (Pi.single p 1) i
  rw [T.beta_separable_eval,T.maskLin_dot,single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
  change _=z i*((T.U i).mulVec eta) p
  simpa only [mul_comm] using hh

def gaugeRightLin (L : Matrix S P K) : Matrix P S K→ₗ[K] Matrix P P K where
  toFun C := C*L
  map_add' C D := Matrix.add_mul C D L
  map_smul' a C := Matrix.smul_mul a C L

theorem gaugeRightLin_injective (L : Matrix S P K) (R : Matrix P S K) (hLR : L*R=1) :
    Function.Injective (gaugeRightLin L) := by
  classical
  intro A B he
  have hh := congrArg (fun C : Matrix P P K=>C*R) he
  change (A*L)*R=(B*L)*R at hh
  simpa [Matrix.mul_assoc,hLR] using hh

#print axioms MatrixTape.BrentExact.conductor_symmetric_gauge
#print axioms MatrixTape.beta_separable_eval
#print axioms MatrixTape.projectivity_from_second
#print axioms gaugeRightLin_injective
end M3Foundation
