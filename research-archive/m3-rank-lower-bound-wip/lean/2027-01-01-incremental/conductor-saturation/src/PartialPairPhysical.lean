import PartialPairStationarity
import ConductorIdentities
/-! Actual partial first-conductor pair representatives, injection,
reciprocity and native joint compatibility for two selected mask words.
No full first-conductor assumption. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]

noncomputable def MatrixTape.BrentExact.partialRepLin
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (D:Submodule K (I→K)) (m:I→K)
    (hm:∀ d∈D,m*d∈T.testCode) : D→ₗ[K]Matrix P S K := by
  let A:=T.gammaLin
  let e:=LinearEquiv.ofInjective A h.gammaLin_injective
  let f:D→ₗ[K]A.range := ((diagMul m).domRestrict D).codRestrict A.range (fun d=>hm d.val d.property)
  exact e.symm.toLinearMap.comp f

theorem MatrixTape.BrentExact.partialRepLin_gamma
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (D:Submodule K (I→K)) (m:I→K)
    (hm:∀ d∈D,m*d∈T.testCode) (d:D) :
    T.gammaLin (h.partialRepLin D m hm d)=m*d.val := by
  let A:=T.gammaLin
  let e:=LinearEquiv.ofInjective A h.gammaLin_injective
  let x:A.range:=⟨m*d.val,hm d.val d.property⟩
  have he:=e.apply_symm_apply x
  exact congrArg Subtype.val he

theorem MatrixTape.BrentExact.partialRepLin_injective
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (D:Submodule K (I→K)) (m:I→K)
    (hm:∀ d∈D,m*d∈T.testCode) (hm0:∀ i,m i≠0) : Function.Injective (h.partialRepLin D m hm) := by
  intro d d' he
  have hh:=congrArg T.gammaLin he
  rw [h.partialRepLin_gamma,h.partialRepLin_gamma] at hh
  exact Subtype.ext (diagMul_injective_of_full_support m hm0 hh)

theorem MatrixTape.BrentExact.partial_pair_reciprocity
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (eta:Q→K) (heta:eta≠0)
    (u v:P→K) (d:I→K) (C0 C1:Matrix P S K)
    (hC0:∀ i,T.gamma C0 i=T.maskLin eta u i*d i)
    (hC1:∀ i,T.gamma C1 i=T.maskLin eta v i*d i) :
    Matrix.vecMul v C0=Matrix.vecMul u C1 := by
  have he : outerColumnLin eta v*C0=outerColumnLin eta u*C1 := by
    rw [← h.mul_cycleAC (outerColumnLin eta v) C0,← h.mul_cycleAC (outerColumnLin eta u) C1]
    apply Finset.sum_congr rfl
    intro i hi
    have hv:T.alpha (outerColumnLin eta v) i=T.maskLin eta v i:=rfl
    have hu:T.alpha (outerColumnLin eta u) i=T.maskLin eta u i:=rfl
    rw [hC0,hC1,hv,hu]
    congr 1;ring
  rw [outerColumnLin_apply,outerColumnLin_apply,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul] at he
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord heta
  funext s
  exact mul_left_cancel₀ hq (congrArg (fun M:Matrix Q S K=>M q s) he)

theorem MatrixTape.BrentExact.partial_pair_compatibility
    {T:MatrixTape K P Q S I} (h:T.BrentExact) (eta:Q→K)
    (u v:P→K) (d z:I→K) (C0 C1:Matrix P S K) (B0 B1:Matrix S Q K)
    (hC0:∀ i,T.gamma C0 i=T.maskLin eta u i*d i)
    (hC1:∀ i,T.gamma C1 i=T.maskLin eta v i*d i)
    (hB0:∀ i,T.beta B0 i=T.maskLin eta u i*z i)
    (hB1:∀ i,T.beta B1 i=T.maskLin eta v i*z i) :
    C0*B1=C1*B0 := by
  rw [← h.mul_cycleCB C0 B1,← h.mul_cycleCB C1 B0]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hB1,hC0,hB0,hC1]
  congr 1;ring

#print axioms MatrixTape.BrentExact.partialRepLin_gamma
#print axioms MatrixTape.BrentExact.partialRepLin_injective
#print axioms MatrixTape.BrentExact.partial_pair_reciprocity
#print axioms MatrixTape.BrentExact.partial_pair_compatibility
end M3Foundation
