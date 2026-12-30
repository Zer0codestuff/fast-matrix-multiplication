import RestrictedTape
/-! Generic avoidance of all possible rank-one normals with prescribed column;
the proof does not classify matrix pencils and works for arbitrary small normal
spaces. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native M3Conductor M3Pointcap
variable {K Q S : Type*} [Field K] [Fintype Q] [Fintype S]

/-- Span of column directions occurring in a rank-one member of N. -/
def normalRankOneColumns (N : Submodule K (Matrix Q S K)) : Submodule K (Q→K) :=
  Submodule.span K {a | ∃ r : S→K,r≠0 ∧ Matrix.vecMulVec a r∈N}

theorem normalRankOneColumns_finrank [Infinite K]
    (N : Submodule K (Matrix Q S K)) :
    Module.finrank K (normalRankOneColumns N)≤Module.finrank K N := by
  classical
  let X : Set (Q→K) := {a | ∃ r : S→K,r≠0 ∧ Matrix.vecMulVec a r∈N}
  obtain ⟨G,hG,_,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K X
  have hex (a : ↥G) : ∃ r : S→K,r≠0 ∧ Matrix.vecMulVec a.val r∈N :=
    hG a.property
  choose r hr0 hrN using hex
  have hproper (a : ↥G) : (dotLin (r a)).ker≠⊤ := by
    intro he
    have hh := LinearMap.ker_eq_top.mp he
    obtain ⟨s,hs⟩ := M3Pointcap.exists_nonzero_coord (hr0 a)
    have hz := LinearMap.congr_fun hh (Pi.single s (1:K))
    change dotProduct (r a) (Pi.single s 1)=0 at hz
    rw [dotProduct_single, mul_one] at hz
    exact hs hz
  obtain ⟨x,hx⟩ := M3Conductor.exists_avoid_fintype (fun a : ↥G=>(dotLin (r a)).ker) hproper
  let L := rightApply (S := Q) x
  have hle : normalRankOneColumns N≤N.map L := by
    change Submodule.span K X≤N.map L
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro a ha
    let b : ↥G := ⟨a,ha⟩
    have hd : dotProduct (r b) x≠0 := by
      intro he
      apply hx b
      exact LinearMap.mem_ker.mpr he
    refine ⟨(dotProduct (r b) x)⁻¹ • Matrix.vecMulVec a (r b),
      N.smul_mem _ (hrN b),?_⟩
    change ((dotProduct (r b) x)⁻¹ • Matrix.vecMulVec a (r b)).mulVec x=a
    rw [Matrix.smul_mulVec,Matrix.vecMulVec_mulVec]
    funext q
    change (dotProduct (r b) x)⁻¹*(a q*dotProduct (r b) x)=a q
    field_simp [hd]
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

def normalColumnBank (eta : Q→K) : Submodule K (Matrix Q S K) :=
  (outerColumnLin (P := S) eta).range

theorem normalColumnBank_finrank (eta : Q→K) (heta : eta≠0) :
    Module.finrank K (normalColumnBank (S:=S) eta)=Fintype.card S := by
  have hinj : Function.Injective (outerColumnLin (P:=S) eta) := by
    obtain ⟨q,hq⟩ := M3Pointcap.exists_nonzero_coord heta
    intro u v he
    funext s
    have hh := congrFun (congrFun he q) s
    exact mul_left_cancel₀ hq hh
  unfold normalColumnBank
  rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem normalColumnBank_disjoint (N : Submodule K (Matrix Q S K))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) :
    Disjoint N (normalColumnBank (S:=S) eta) := by
  apply disjoint_iff_inf_le.mpr
  intro M hm
  change M=0
  obtain ⟨r,he⟩ := hm.2
  have hr : r=0 := by
    by_contra hr0
    apply heta
    apply Submodule.subset_span
    refine ⟨r,hr0,?_⟩
    change (outerColumnLin eta) r∈N
    rw [he]
    exact hm.1
  rw [← he,hr,map_zero]

theorem trace_outer_normal (B : Matrix S Q K) (eta : Q→K) (r : S→K) :
    traceLinearMap B (Matrix.vecMulVec eta r)=dotProduct r (B.mulVec eta) := by
  change (∑ s,∑ q,B s q*(eta q*r s))=_
  simp only [dotProduct,Matrix.mulVec]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem normalTests_columnBank (eta : Q→K) :
    normalTests (normalColumnBank (S:=S) eta)=(rightApply (S:=S) eta).ker := by
  classical
  ext B
  rw [mem_normalTests,LinearMap.mem_ker]
  constructor
  · intro h
    funext s
    have hh := h (Matrix.vecMulVec eta (Pi.single s (1:K))) ⟨Pi.single s 1,rfl⟩
    rw [trace_outer_normal,single_dotProduct,one_mul] at hh
    exact hh
  · intro h M hm
    obtain ⟨r,rfl⟩ := hm
    change traceLinearMap B (Matrix.vecMulVec eta r)=0
    rw [trace_outer_normal]
    change B.mulVec eta=0 at h
    rw [h,dotProduct_zero]

theorem normalTests_sup (N L : Submodule K (Matrix Q S K)) :
    normalTests (N⊔L)=normalTests N⊓normalTests L := by
  unfold normalTests
  rw [Submodule.dualAnnihilator_sup_eq,Submodule.comap_inf]

theorem normalTests_zero_finrank (N : Submodule K (Matrix Q S K))
    (eta : Q→K) (heta : eta∉normalRankOneColumns N) :
    Module.finrank K (↥(normalTests N⊓(rightApply (S:=S) eta).ker))+
      Module.finrank K N+Fintype.card S=Fintype.card S*Fintype.card Q := by
  have heta0 : eta≠0 := fun he=>heta (he.symm ▸ (normalRankOneColumns N).zero_mem)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq N (normalColumnBank (S:=S) eta)
  rw [(disjoint_iff_inf_le.mp (normalColumnBank_disjoint N eta heta)).antisymm bot_le,
    finrank_bot,add_zero,normalColumnBank_finrank eta heta0] at hd
  have h := normalTests_finrank (N⊔normalColumnBank (S:=S) eta)
  rw [normalTests_sup,normalTests_columnBank] at h
  omega

#print axioms normalRankOneColumns_finrank
#print axioms normalTests_zero_finrank
end M3Foundation
