import CommonDirection
import RectangleStationary
/-! Both generic direction banks have capacity two in each actual
length-fifteen rectangle. Normalized equality classes inherit this cap. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q] [Nonempty S]

theorem rectangle_U_eval_cap {R : MatrixTape K S (Fin 2) Q I} (h : R.BrentExact)
    (hs : Fintype.card S=3) (hq : Fintype.card Q=3) (hr : Fintype.card I≤15)
    (eta : Fin 2→K) (hgood : rectangleDirectionGood R eta)
    (G : Finset I) (b : S→K) (hb : b≠0) (hG : ∀ i∈G,(R.U i).mulVec eta∈K ∙ b) : G.card≤2 := by
  apply matrix_eval_class_cap R.U eta hgood.1 hgood.2.1 _ 2 _ (by decide) G b hb hG
  · intro i j hij c he
    exact rect_W_no_proportional h.reverse hs hq (by decide) hr i j hij c (by simp [MatrixTape.reverse,he])
  · intro a ha G' hG'
    apply weak_point2 h hs (by decide) hq hr a ha G'
    intro i hi q
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hG' i hi q)
    exact ⟨c,fun p=>(congrFun hc p).symm⟩

theorem rectangle_V_eval_cap {R : MatrixTape K S (Fin 2) Q I} (h : R.BrentExact)
    (hs : Fintype.card S=3) (hq : Fintype.card Q=3) (hr : Fintype.card I≤15)
    (eta : Fin 2→K) (hgood : rectangleDirectionGood R eta)
    (G : Finset I) (b : Q→K) (hb : b≠0)
    (hG : ∀ i∈G,(R.V i).transpose.mulVec (perp2 eta)∈K ∙ b) : G.card≤2 := by
  apply matrix_eval_class_cap (fun i=>(R.V i).transpose) (perp2 eta) hgood.2.2.1 hgood.2.2.2.1 _ 2 _ (by decide) G b hb hG
  · intro i j hij c he
    have he' := congrArg Matrix.transpose he
    exact rect_W_no_proportional h.rotate.rotate hq hs (by decide) hr i j hij c (by simpa [MatrixTape.rotate] using he')
  · intro a ha G' hG'
    apply weak_point2 h.reverse.rotate hq (by decide) hs hr a ha G'
    intro i hi q
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hG' i hi q)
    exact ⟨c,fun p=>(congrFun hc p).symm⟩

theorem normalized_equalityClass_le_two {R : MatrixTape K S (Fin 2) Q I} (h : R.BrentExact)
    (hs : Fintype.card S=3) (hq : Fintype.card Q=3) (hr : Fintype.card I≤15)
    (eta : Fin 2→K) (hgood : rectangleDirectionGood R eta)
    (c : I→K) (hc : ∀ i,c i≠0) (i : I) :
    (equalityClass ((R.rescaleU c).maskForm eta) i).card≤2 := by
  classical
  apply rectangle_U_eval_cap h hs hq hr eta hgood _ ((R.U i).mulVec eta) (hgood.1 i)
  intro j hj
  have he := (mem_equalityClass ((R.rescaleU c).maskForm eta) i j).mp hj
  have he' : ((R.rescaleU c).U j).mulVec eta=((R.rescaleU c).U i).mulVec eta := by
    funext p
    have hh := LinearMap.congr_fun he (Pi.single p 1)
    change (R.rescaleU c).maskLin eta (Pi.single p 1) j=(R.rescaleU c).maskLin eta (Pi.single p 1) i at hh
    rw [MatrixTape.maskLin_dot,MatrixTape.maskLin_dot,single_dotProduct,single_dotProduct,one_mul,one_mul] at hh
    exact hh
  have hs' : (c j)⁻¹ • (R.U j).mulVec eta=(c i)⁻¹ • (R.U i).mulVec eta := by
    simpa [MatrixTape.rescaleU,Matrix.smul_mulVec] using he'
  have hh := congrArg (fun x : S→K=>c j • x) hs'
  rw [smul_smul,smul_smul,mul_inv_cancel₀ (hc j),one_smul] at hh
  exact Submodule.mem_span_singleton.mpr ⟨c j*(c i)⁻¹,hh.symm⟩

#print axioms rectangle_U_eval_cap
#print axioms rectangle_V_eval_cap
#print axioms normalized_equalityClass_le_two
end M3Native
