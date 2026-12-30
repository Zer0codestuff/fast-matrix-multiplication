import PivotFamily
import GenericMaskOpen
import EvalClassCap
/-! Select a single two-coordinate direction for every legitimate pivot
rectangle, including the dual annihilator evaluation on its narrow bank. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q] [Nonempty S] [DecidableEq I]

def perp2 (eta : Fin 2→K) : Fin 2→K := ![-eta 1,eta 0]

theorem perp2_dot (eta : Fin 2→K) : dotProduct (perp2 eta) eta=0 := by
  simp [dotProduct,Fin.sum_univ_two,perp2]
  ring

theorem perp2_nonzero {eta : Fin 2→K} (heta : eta≠0) : perp2 eta≠0 := by
  intro he
  apply heta
  funext i
  fin_cases i
  · exact congrFun he 1
  · exact neg_eq_zero.mp (congrFun he 0)

theorem perp2_surjective : Function.Surjective (perp2 : (Fin 2→K)→Fin 2→K) := by
  intro x
  refine ⟨![x 1,-x 0],?_⟩
  funext i
  fin_cases i <;> simp [perp2]

def perpRight {P : Type*} (A : Matrix P (Fin 2) K) : Matrix P (Fin 2) K :=
  fun p q=>if q=0 then A p 1 else -A p 0

theorem perpRight_eval {P : Type*} (A : Matrix P (Fin 2) K) (eta : Fin 2→K) :
    (perpRight A).mulVec eta=A.mulVec (perp2 eta) := by
  funext p
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,perpRight,perp2]
  ring

theorem perpRight_nonzero {P : Type*} {A : Matrix P (Fin 2) K} (hA : A≠0) : perpRight A≠0 := by
  intro he; apply hA
  ext p q
  fin_cases q
  · have hh := congrFun (congrFun he p) 1
    exact neg_eq_zero.mp hh
  · exact congrFun (congrFun he p) 0

/-- All ingredients for normalization, together with two generic
matrix direction families in the same chosen eta chart. -/
def rectangleDirectionGood (R : MatrixTape K S (Fin 2) Q I) (eta : Fin 2→K) : Prop :=
  (∀ i,(R.U i).mulVec eta≠0) ∧ MMRank.MatrixDirectionGeneric R.U eta ∧
  (∀ i,(R.V i).transpose.mulVec (perp2 eta)≠0) ∧
  MMRank.MatrixDirectionGeneric (fun i=>(R.V i).transpose) (perp2 eta) ∧
  ∀ u : S→K,u≠0→∀ B : Matrix Q (Fin 2) K,
    (∀ i,R.maskLin eta u i*R.beta B i=0)→B=0

theorem rectangle_direction_open (R : MatrixTape K S (Fin 2) Q I) (h : R.BrentExact)
    (hs : Fintype.card S=3) (hq : Fintype.card Q=3) (hr : Fintype.card I≤15) :
    ∃ g : MvPolynomial (Fin 2) K,g≠0 ∧ ∀ eta, MvPolynomial.eval eta g≠0→ rectangleDirectionGood R eta := by
  classical
  have hU (i : I) : R.U i≠0 := by
    intro he
    exact rect_W_nonzero h.reverse hs hq (by decide) hr i (by simp [MatrixTape.reverse,he])
  have hV (i : I) : (R.V i).transpose≠0 := by
    intro he
    exact rect_W_nonzero h.rotate.rotate hq hs (by decide) hr i (Matrix.transpose_eq_zero.mp he)
  obtain ⟨g₁,h₁,H₁⟩ := matrix_direction_open R.U hU
  obtain ⟨g₂,h₂,H₂⟩ := matrix_direction_open (fun i=>perpRight (R.V i).transpose) (fun i=>perpRight_nonzero (hV i))
  obtain ⟨g₃,h₃,H₃⟩ := h.generic_mask_open
  refine ⟨g₁*g₂*g₃,mul_ne_zero (mul_ne_zero h₁ h₂) h₃,fun eta heta=>?_⟩
  simp only [map_mul,mul_ne_zero_iff] at heta
  obtain ⟨hn₁,hgen₁⟩ := H₁ eta heta.1.1
  obtain ⟨hn₂,hgen₂⟩ := H₂ eta heta.1.2
  refine ⟨hn₁,hgen₁,fun i=>by simpa [perpRight_eval] using hn₂ i,?_,H₃ eta heta.2⟩
  intro i j hpair x p q
  obtain ⟨y,rfl⟩ := perp2_surjective x
  simpa [perpRight_eval] using hgen₂ i j (by simpa [perpRight_eval] using hpair) y p q

/-- One shared direction, rather than a direction depending on a later
choice of the adjacent pivots. -/
theorem offender_common_direction (T : MatrixTape K (Option (Fin 2)) Q S I) (h : T.BrentExact)
    (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4) :
    ∃ eta : Fin 2→K,eta≠0 ∧ ∀ J : Pivot T,
      rectangleDirectionGood ((pivotTape T J).rotate.rotate) eta := by
  classical
  have hJ (J : Pivot T) : ∃ g : MvPolynomial (Fin 2) K,g≠0 ∧ ∀ eta,MvPolynomial.eval eta g≠0→
        rectangleDirectionGood ((pivotTape T J).rotate.rotate) eta := by
    apply rectangle_direction_open (pivotTape T J).rotate.rotate (pivotTape_exact h J).rotate.rotate hs hq
    rw [Fintype.card_coe,pivotRetained_card T J hr h4]
  choose g hg hg' using hJ
  let G : Sum Unit (Pivot T)→MvPolynomial (Fin 2) K := Sum.elim (fun _=>MvPolynomial.X 0) g
  have hG (j : Sum Unit (Pivot T)) : G j≠0 := by
    cases j with
    | inl a => exact MvPolynomial.X_ne_zero _
    | inr J => exact hg J
  obtain ⟨eta,heta⟩ := MMRank.exists_eval_all_ne_zero G hG
  have h0 : eta 0≠0 := by simpa [G] using heta (Sum.inl ())
  exact ⟨eta,fun he=>h0 (congrFun he 0),fun J=>hg' J eta (heta (Sum.inr J))⟩

#print axioms perp2_dot
#print axioms rectangle_direction_open
#print axioms offender_common_direction
end M3Native
