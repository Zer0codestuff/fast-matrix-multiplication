import TwoTriangleBankSeven

/-! Six actual incoming product codes lie in the literal dual relation
spaces of dimension three. The four source masks are genuinely rank
two on the literal ESeven bank. No genericity or full-activity premise
enters these exact code interfaces. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
local notation "TEv" => M3Foundation.TwoTriangle.ev
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

def wordsOf (w:Fin 2→Mat3 K) (v:Fin 10→Mat3 K):Fin 2→Fin 10→K:=
  fun i j=>TEv (w i) (v j)

def productWord (u v:Fin 2→Fin 10→K) (ij:Fin 2×Fin 2):Fin 10→K:=
  fun j=>u ij.1 j*v ij.2 j

def productCode (u v:Fin 2→Fin 10→K):Submodule K (Fin 10→K):=
  Submodule.span K (Set.range (productWord u v))

theorem productCode_le_of_words (u v:Fin 2→Fin 10→K) (W:Submodule K (Fin 10→K))
    (h:∀i j,productWord u v (i,j)∈W):productCode u v≤W:=by
  apply Submodule.span_le.mpr
  rintro d ⟨⟨i,j⟩,rfl⟩;exact h i j

namespace ExactTriangleChart
variable {K:Type*} [Field K] (D:ExactTriangleChart K)


def codeVf:Submodule K (Fin 10→K):=
  productCode (wordsOf (TFwd (D.C.x 5)) D.R.U) (wordsOf TPlus D.R.W)
theorem codeVf_le: D.codeVf≤relationSpace D.R.V:=by
  apply productCode_le_of_words
  intro i j
  apply (relationSpace_iff D.R.V _).mpr
  exact M3Foundation.TwoTriangle.critical_Vf D.C D.R D.exact i j
theorem codeVf_rank_le:Module.finrank K D.codeVf≤3:=by
  rw [←D.relation_V_rank]
  exact Submodule.finrank_mono D.codeVf_le

def codeVr:Submodule K (Fin 10→K):=
  productCode (wordsOf (TRev (D.C.x 1)) D.R.W) (wordsOf TMinus D.R.U)
theorem codeVr_le: D.codeVr≤relationSpace D.R.V:=by
  apply productCode_le_of_words
  intro i j
  apply (relationSpace_iff D.R.V _).mpr
  exact M3Foundation.TwoTriangle.critical_Vr D.C D.R D.exact i j
theorem codeVr_rank_le:Module.finrank K D.codeVr≤3:=by
  rw [←D.relation_V_rank]
  exact Submodule.finrank_mono D.codeVr_le

def codeWf:Submodule K (Fin 10→K):=
  productCode (wordsOf (TFwd (D.C.x 0)) D.R.V) (wordsOf TPlus D.R.U)
theorem codeWf_le: D.codeWf≤relationSpace D.R.W:=by
  apply productCode_le_of_words
  intro i j
  apply (relationSpace_iff D.R.W _).mpr
  exact M3Foundation.TwoTriangle.critical_Wf D.C D.R D.exact i j
theorem codeWf_rank_le:Module.finrank K D.codeWf≤3:=by
  rw [←D.relation_W_rank]
  exact Submodule.finrank_mono D.codeWf_le

def codeWr:Submodule K (Fin 10→K):=
  productCode (wordsOf (TRev (D.C.x 2)) D.R.U) (wordsOf TMinus D.R.V)
theorem codeWr_le: D.codeWr≤relationSpace D.R.W:=by
  apply productCode_le_of_words
  intro i j
  apply (relationSpace_iff D.R.W _).mpr
  exact M3Foundation.TwoTriangle.critical_Wr D.C D.R D.exact i j
theorem codeWr_rank_le:Module.finrank K D.codeWr≤3:=by
  rw [←D.relation_W_rank]
  exact Submodule.finrank_mono D.codeWr_le

def codeUf:Submodule K (Fin 10→K):=
  productCode (wordsOf (TFwd (D.C.x 3)) D.R.W) (wordsOf TPlus D.R.V)
theorem codeUf_le: D.codeUf≤relationSpace D.R.U:=by
  apply productCode_le_of_words
  intro i j
  apply (relationSpace_iff D.R.U _).mpr
  exact M3Foundation.TwoTriangle.critical_Uf D.C D.R D.exact i j
theorem codeUf_rank_le:Module.finrank K D.codeUf≤3:=by
  rw [←D.relation_U_rank]
  exact Submodule.finrank_mono D.codeUf_le

def codeUr:Submodule K (Fin 10→K):=
  productCode (wordsOf (TRev (D.C.x 4)) D.R.V) (wordsOf TMinus D.R.W)
theorem codeUr_le: D.codeUr≤relationSpace D.R.U:=by
  apply productCode_le_of_words
  intro i j
  apply (relationSpace_iff D.R.U _).mpr
  exact M3Foundation.TwoTriangle.critical_Ur D.C D.R D.exact i j
theorem codeUr_rank_le:Module.finrank K D.codeUr≤3:=by
  rw [←D.relation_U_rank]
  exact Submodule.finrank_mono D.codeUr_le

end ExactTriangleChart

def maskEval (w:Fin 2→Mat3 K):Mat3 K→ₗ[K](Fin 2→K) where
  toFun M i:=TEv (w i) M
  map_add' M N:=by
    funext j
    simp [M3Foundation.TwoTriangle.ev,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c M:=by
    funext j
    simp [M3Foundation.TwoTriangle.ev,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem mask_eval_fwd (s:K) (y:Fin 2→K):
    maskEval (TFwd s) (embedSeven ![y 1,0,y 0,0,0,0,0])=y:=by
  funext i;fin_cases i <;>simp [maskEval,M3Foundation.TwoTriangle.forward,embedSeven,M3Foundation.TwoTriangle.ev_add,
    M3Foundation.TwoTriangle.ev_smul,M3Foundation.TwoTriangle.ev_coord]
theorem mask_eval_rev (s:K) (y:Fin 2→K):
    maskEval (TRev s) (embedSeven ![y 1,0,y 0,0,0,0,0])=y:=by
  funext i;fin_cases i <;>simp [maskEval,M3Foundation.TwoTriangle.reverse,embedSeven,M3Foundation.TwoTriangle.ev_sub,
    M3Foundation.TwoTriangle.ev_smul,M3Foundation.TwoTriangle.ev_coord]
theorem mask_eval_plus (y:Fin 2→K):
    maskEval TPlus (embedSeven ![0,y 0,0,0,0,0,y 1])=y:=by
  funext i;fin_cases i <;>simp [maskEval,M3Foundation.TwoTriangle.plusStar,embedSeven,M3Foundation.TwoTriangle.ev_coord]
theorem mask_eval_minus (y:Fin 2→K):
    maskEval TMinus (embedSeven ![0,0,0,0,y 0,0,y 1])=y:=by
  funext i;fin_cases i <;>simp [maskEval,M3Foundation.TwoTriangle.minusStar,embedSeven,M3Foundation.TwoTriangle.ev_sub,
    M3Foundation.TwoTriangle.ev_coord]

theorem mask_literal_span_top (w:Fin 2→Mat3 K) (v:Fin 10→Mat3 K)
    (hv:bankSpan v=ESeven) (hs:Function.Surjective ((maskEval w).comp embedSeven)):
    Submodule.span K (Set.range (fun j=>maskEval w (v j)))=⊤:=by
  have he:(bankSpan v).map (maskEval w)=Submodule.span K (Set.range (fun j=>maskEval w (v j))):=by
    rw [bankSpan,Submodule.map_span]
    congr 1
    ext y;constructor
    · rintro ⟨x,⟨j,rfl⟩,rfl⟩;exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩;exact ⟨v j,⟨j,rfl⟩,rfl⟩
  rw [←he,hv]
  apply top_unique
  intro y hy
  obtain ⟨x,hx⟩:=hs y
  exact ⟨embedSeven x,⟨x,rfl⟩,hx⟩

theorem mask_fwd_span_top (s:K) (v:Fin 10→Mat3 K) (hv:bankSpan v=ESeven):
    Submodule.span K (Set.range (fun j=>maskEval (TFwd s) (v j)))=⊤:=
  mask_literal_span_top _ _ hv (fun y=>⟨![y 1,0,y 0,0,0,0,0],mask_eval_fwd s y⟩)
theorem mask_rev_span_top (s:K) (v:Fin 10→Mat3 K) (hv:bankSpan v=ESeven):
    Submodule.span K (Set.range (fun j=>maskEval (TRev s) (v j)))=⊤:=
  mask_literal_span_top _ _ hv (fun y=>⟨![y 1,0,y 0,0,0,0,0],mask_eval_rev s y⟩)
theorem mask_plus_span_top (v:Fin 10→Mat3 K) (hv:bankSpan v=ESeven):
    Submodule.span K (Set.range (fun j=>maskEval TPlus (v j)))=⊤:=
  mask_literal_span_top _ _ hv (fun y=>⟨![0,y 0,0,0,0,0,y 1],mask_eval_plus y⟩)
theorem mask_minus_span_top (v:Fin 10→Mat3 K) (hv:bankSpan v=ESeven):
    Submodule.span K (Set.range (fun j=>maskEval TMinus (v j)))=⊤:=
  mask_literal_span_top _ _ hv (fun y=>⟨![0,0,0,0,y 0,0,y 1],mask_eval_minus y⟩)

#print axioms ExactTriangleChart.codeVf_le
#print axioms ExactTriangleChart.codeVr_le
#print axioms ExactTriangleChart.codeWf_le
#print axioms ExactTriangleChart.codeWr_le
#print axioms ExactTriangleChart.codeUf_le
#print axioms ExactTriangleChart.codeUr_le
#print axioms mask_literal_span_top
end M3TwoTriangle
