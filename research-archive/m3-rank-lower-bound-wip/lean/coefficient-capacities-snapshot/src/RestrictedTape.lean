import StrongPointcap
import NativeSlice
/-! Exact residual matrix multiplication on a physical second-test subspace.
This interface is needed for the audited codimension-one and -two native
rank bounds, and never asserts that a restricted tape is a full tape. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- Physical tests annihilating a subspace of literal second coefficients. -/
def normalTests (N : Submodule K (Matrix Q S K)) : Submodule K (Matrix S Q K) :=
  N.dualAnnihilator.comap traceLinearMap

theorem mem_normalTests (N : Submodule K (Matrix Q S K)) (B : Matrix S Q K) :
    B∈normalTests N↔∀ V∈N,traceLinearMap B V=0 := by
  exact Submodule.mem_dualAnnihilator _

theorem traceLinearMap_injective : Function.Injective
    (traceLinearMap : Matrix S Q K→ₗ[K] Module.Dual K (Matrix Q S K)) := by
  exact tracePairLin_injective

theorem normalTests_finrank (N : Submodule K (Matrix Q S K)) :
    Module.finrank K (normalTests N)+Module.finrank K N=Fintype.card S*Fintype.card Q := by
  have he := (Submodule.equivMapOfInjective _ traceLinearMap_injective (normalTests N)).finrank_eq
  have hmap : (normalTests N).map traceLinearMap=N.dualAnnihilator :=
    Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr traceLinearMap_surjective]; exact le_top)
  rw [hmap] at he
  have hh := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  rw [Module.finrank_matrix,Module.finrank_self,mul_one,mul_comm (Fintype.card Q)] at hh
  omega

/-- Both native bilinear contractions are exact for the retained second
physical tests. First/third test spaces remain full. -/
def MatrixTape.RestrictedExact (T : MatrixTape K P Q S I) (N : Submodule K (Matrix S Q K)) : Prop :=
  (∀ A B,B∈N→(∑ i,(T.alpha A i*T.beta B i) • T.W i)=B*A) ∧
  (∀ C B,B∈N→(∑ i,(T.gamma C i*T.beta B i) • T.U i)=C*B)

theorem MatrixTape.BrentExact.restricted {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (N : Submodule K (Matrix S Q K)) : T.RestrictedExact N :=
  ⟨fun A B _=>h.mul_eq A B,fun C B _=>by simpa only [mul_comm] using h.mul_cycleCB C B⟩

theorem MatrixTape.beta_zero_of_normal (T : MatrixTape K P Q S I) (N : Submodule K (Matrix Q S K))
    (B : Matrix S Q K) (hB : B∈normalTests N) (i : I) (hi : T.V i∈N) : T.beta B i=0 := by
  have hh := (mem_normalTests N B).mp hB (T.V i) hi
  change (∑ s,∑ q,B s q*T.V i q s)=0 at hh
  exact hh

theorem MatrixTape.BrentExact.restrict_delete_V
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (N : Submodule K (Matrix Q S K))
    (G : Finset I) (hG : ∀ i∉G,T.V i∈N) : (T.onFinset G).RestrictedExact (normalTests N) := by
  classical
  constructor
  · intro A B hB
    change (∑ i : ↥G,(T.alpha A i.val*T.beta B i.val) • T.W i.val)=B*A
    rw [← (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i : I=>(T.alpha A i*T.beta B i) • T.W i)),← h.mul_eq A B]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    simp [T.beta_zero_of_normal N B hB i (hG i hnot)]
  · intro C B hB
    change (∑ i : ↥G,(T.gamma C i.val*T.beta B i.val) • T.U i.val)=C*B
    rw [← (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i : I=>(T.gamma C i*T.beta B i) • T.U i)),← h.mul_cycleCB C B]
    simp_rw [mul_comm (T.gamma C _)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i hi hnot
    simp [T.beta_zero_of_normal N B hB i (hG i hnot)]

/-- No nonzero physical matrix can annihilate on the right all tests of
codimension at most two (and its transpose version is analogous). -/
theorem restricted_right_annihilator_zero (N : Submodule K (Matrix S Q K))
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3) (hn:7≤Module.finrank K N)
    (A : Matrix Q P K) (hA : ∀ B∈N,B*A=0) : A=0 := by
  classical
  by_contra hne
  have hp : ∃ p : P,(fun q=>A q p)≠0 := by
    by_contra! h
    apply hne
    ext q p
    exact congrFun (h p) q
  obtain ⟨p,hp⟩ := hp
  let a := fun q=>A q p
  have hle : N≤(rightApply (S := S) a).ker := by
    intro B hB
    apply LinearMap.mem_ker.mpr
    funext s
    exact congrFun (congrFun (hA B hB) s) p
  have hdim := LinearMap.finrank_range_add_finrank_ker (rightApply (S := S) a)
  rw [LinearMap.range_eq_top.mpr (rightApply_surjective a hp),finrank_top,Module.finrank_fintype_fun_eq_card,
    Module.finrank_matrix,Module.finrank_self,mul_one,hq,hs] at hdim
  have hh := Submodule.finrank_mono hle
  omega

theorem MatrixTape.RestrictedExact.alpha_injective_codim2
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3) (hn:7≤Module.finrank K N) :
    Function.Injective T.alphaLin := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro A hA
  change A=0
  apply restricted_right_annihilator_zero N hq hs hn A
  intro B hB
  rw [← h.1 A B hB]
  apply Finset.sum_eq_zero
  intro i hi
  have hz : T.alpha A i=0 := congrFun (LinearMap.mem_ker.mp hA) i
  simp [hz]

theorem MatrixTape.RestrictedExact.gamma_injective_codim2
    {T : MatrixTape K P Q S I} {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N)
    (hq:Fintype.card Q=3) (hs:Fintype.card S=3) (hn:7≤Module.finrank K N) :
    Function.Injective T.gammaLin := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro C hC
  change C=0
  let tr := (Matrix.transposeLinearEquiv S Q K K).toLinearMap
  let N' := N.map tr
  have hn' : 7≤Module.finrank K N' := by
    rw [← (Submodule.equivMapOfInjective _ (Matrix.transposeLinearEquiv S Q K K).injective N).finrank_eq]
    exact hn
  have he : C.transpose=0 := by
    apply restricted_right_annihilator_zero N' hs hq hn' C.transpose
    rintro _ ⟨B,hB,rfl⟩
    change B.transpose*C.transpose=0
    rw [← Matrix.transpose_mul,← h.2 C B hB]
    have hz (i : I) : T.gamma C i=0 := congrFun (LinearMap.mem_ker.mp hC) i
    simp [hz]
  exact Matrix.transpose_eq_zero.mp he

theorem MatrixTape.RestrictedExact.beta_injective {T : MatrixTape K P Q S I}
    {N : Submodule K (Matrix S Q K)} (h : T.RestrictedExact N) [Nonempty P] :
    Function.Injective (T.betaLin.comp N.subtype) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro B hB
  apply Subtype.ext
  change B.val=0
  ext s q
  let p : P := Classical.choice ‹Nonempty P›
  let A := Matrix.vecMulVec (Pi.single q (1 : K)) (Pi.single p (1 : K))
  have hh := h.1 A B.val B.property
  have hz (i : I) : T.beta B.val i=0 := congrFun (LinearMap.mem_ker.mp hB) i
  simp [hz] at hh
  have he := congrFun (congrFun hh.symm s) p
  simpa [A,Matrix.mul_vecMulVec,Matrix.mulVec_single_one,Matrix.vecMulVec_apply,Pi.single_apply] using he

#print axioms normalTests_finrank
#print axioms MatrixTape.BrentExact.restrict_delete_V
#print axioms MatrixTape.RestrictedExact.alpha_injective_codim2
#print axioms MatrixTape.RestrictedExact.gamma_injective_codim2
#print axioms MatrixTape.RestrictedExact.beta_injective
end M3Foundation
