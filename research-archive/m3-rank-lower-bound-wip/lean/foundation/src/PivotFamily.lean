import Offender
/-! Choose the actual graph correction for every legitimate two-label pivot.
The choice is fixed independently of later generic directions. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq I]

def Pivot (T : MatrixTape K (Option P) Q S I) :=
  {J : Finset I // J.card=2 ∧ Disjoint (pointLabels T) J ∧
    LinearIndependent K (fun i : {i // i∈J} => dColumn T i)}

noncomputable instance (T : MatrixTape K (Option P) Q S I) : Fintype (Pivot T) :=
  by classical unfold Pivot; infer_instance

noncomputable def pivotCorrection (T : MatrixTape K (Option P) Q S I) (J : Pivot T) :
    (S→K)→ₗ[K] Matrix S P K :=
  Classical.choose (linear_interpolate (Y := Matrix S P K) J.property.2.2
    (fun i : {i // i∈J.val} => fun s p => T.W i s (some p)))

theorem pivotCorrection_at (T : MatrixTape K (Option P) Q S I) (J : Pivot T)
    (i : I) (hi : i∈J.val) :
    pivotCorrection T J (dColumn T i)=(fun s p => T.W i s (some p)) :=
  Classical.choose_spec (linear_interpolate (Y := Matrix S P K) J.property.2.2
    (fun i : {i // i∈J.val} => fun s p => T.W i s (some p))) ⟨i,hi⟩

noncomputable def pivotRetained (T : MatrixTape K (Option P) Q S I) (J : Pivot T) : Finset I :=
  Finset.univ\(pointLabels T∪J.val)

noncomputable def pivotTape (T : MatrixTape K (Option P) Q S I) (J : Pivot T) :
    MatrixTape K P Q S ↥(pivotRetained T J) :=
  (T.cutFirstLane (pivotCorrection T J)).onFinset (pivotRetained T J)

theorem pivotTape_exact {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact) (J : Pivot T) :
    (pivotTape T J).BrentExact := by
  classical
  apply (h.cutFirstLane (pivotCorrection T J)).onFinset
  intro i hi p q q' s s' p'
  have hi' : i∈pointLabels T∪J.val := by
    by_contra hn
    exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
  rcases Finset.mem_union.mp hi' with hi0|hj
  · have hz := congrFun (congrFun (pointLabels_zero T i hi0) p) q
    change T.U i (some p) q=0 at hz
    change T.U i (some p) q*T.V i q' s*(T.W i s' (some p')-pivotCorrection T J (dColumn T i) s' p')=0
    rw [hz,zero_mul,zero_mul]
  · have he := congrArg (fun M : Matrix S P K => M s' p') (pivotCorrection_at T J i hj)
    change pivotCorrection T J (dColumn T i) s' p'=T.W i s' (some p') at he
    change T.U i (some p) q*T.V i q' s*(T.W i s' (some p')-pivotCorrection T J (dColumn T i) s' p')=0
    rw [he,sub_self,mul_zero]

theorem pivotRetained_card (T : MatrixTape K (Option P) Q S I) (J : Pivot T)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4) :
    (pivotRetained T J).card=15 := by
  classical
  rw [pivotRetained,Finset.card_sdiff,Finset.inter_univ,Finset.card_union_of_disjoint J.property.2.1,
    Finset.card_univ,hr,h4,J.property.1]

theorem pivotTape_W (T : MatrixTape K (Option P) Q S I) (J : Pivot T)
    (i : ↥(pivotRetained T J)) :
    (pivotTape T J).W i=(fun s p => T.W i s (some p)-pivotCorrection T J (dColumn T i) s p) := rfl

#print axioms pivotTape_exact
#print axioms pivotRetained_card
#print axioms pivotTape_W
end M3Native
