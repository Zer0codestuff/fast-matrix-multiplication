import ColoopCrossRow

/-! Transfer from the primary V coloop to the twice-cycled U target.
The isolated native selector and normalized singleton test agree on
last row/column up to the exact nonzero response scalar. Cancelling
the common scalar shows the next primary column direction, and the
same literal beta-table support guard forces the next reverse shear
and first row coordinate to be units. No forward-unit premise. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

namespace ExactTriangleChart
namespace VColoopData
namespace BothUnitShape
variable {D:ExactTriangleChart K} {i:Fin 10} {P:D.VColoopData i} (S:P.BothUnitShape)

noncomputable def crossChart (_S:P.BothUnitShape) (hmax:AtomBound6 (K:=K)):ExactTriangleChart K:=(D.cycleChart hmax).cycleChart hmax

structure CrossPrimary (hmax:AtomBound6 (K:=K)) where
  next:(S.crossChart hmax).VColoopData i
  shape:next.BothUnitShape
  reverseUnit:(S.crossChart hmax).C.x 1≠0
  firstRowUnit:next.cRight 0≠0
  column:next.cLeft=next.cLeft 2 • S.crossQ
  coloop:(S.crossChart hmax).VColoop i

/-! An actual normalized selector on the next chart; equality of
last row and column makes its outer left direction explicit. -/
theorem cross_primary (hmax:AtomBound6 (K:=K)) (hx1:D.C.x 1≠0) (hr0:P.cRight 0≠0):
    Nonempty (S.CrossPrimary hmax):=by
  classical
  let Q:=S.crossChart hmax
  obtain ⟨p,hp,h9,hzero,hunit⟩:=S.primary_cross_selector hx1 hr0
  let A:=dyad S.crossQ p
  let k:=D.R.alpha A i
  have hk:k≠0:=hunit
  have hc:Q.VColoop i:=(D.UColoop_transported hmax i).mpr (D.UColoop_of_single_alpha i A hunit hzero)
  obtain ⟨P'⟩:=Q.VColoop_selector i hc
  have hCoeff (j:Fin 10):D.R.alpha P'.B.val j=if j=i then 1 else 0:=P'.beta_eval j
  have hdiff:∀j:Fin 10,D.R.alpha (A-k • P'.B.val) j=0:=by
    intro j
    change D.R.rotate.rotate.betaLin (A-k • P'.B.val) j=0
    rw [map_sub,map_smul]
    change D.R.alpha A j-k*D.R.alpha P'.B.val j=0
    rw [hCoeff]
    by_cases hj:j=i
    · subst j;simp [k]
    · rw [if_neg hj,hzero _ hj,mul_zero,sub_zero]
  have hrow:=D.alpha_kernel_last_row (A-k • P'.B.val) hdiff
  have hcol:=D.alpha_kernel_last_col (A-k • P'.B.val) hdiff
  have hout:P'.B.val=dyad P'.cLeft P'.cRight:=P'.outer
  have hr (q:Fin 3):p q=k*P'.cLeft 2*P'.cRight q:=by
    have he:=congrFun hrow q
    rw [hout] at he
    change (A-k • dyad P'.cLeft P'.cRight).row 2 q=0 at he
    have he':p q-k*(P'.cLeft 2*P'.cRight q)=0:=by
      change (1:K)*p q-k*(P'.cLeft 2*P'.cRight q)=0 at he
      simpa using he
    linear_combination he'
  have ht2:P'.cLeft 2≠0:=by
    intro ht2
    apply hp;funext q
    simpa [ht2] using hr q
  have hr2:P'.cRight 2≠0:=S.t2
  have hp2:p 2≠0:=by rw [hr];exact mul_ne_zero (mul_ne_zero hk ht2) hr2
  have hcolline:P'.cLeft=P'.cLeft 2 • S.crossQ:=by
    funext q
    have he:=congrFun hcol q
    rw [hout] at he
    change (A-k • dyad P'.cLeft P'.cRight).col 2 q=0 at he
    have hq:S.crossQ q*p 2-k*(P'.cLeft q*P'.cRight 2)=0:=by
      simpa [A,Matrix.col,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply] using he
    rw [hr] at hq
    change P'.cLeft q=P'.cLeft 2*S.crossQ q
    apply mul_right_cancel₀ (mul_ne_zero hk hr2)
    linear_combination -hq
  have ht0:P'.cLeft 0= -Q.C.x 1*P'.cLeft 2:=by
    have he:=congrFun hcolline (0:Fin 3)
    change P'.cLeft 0= -D.C.x 4*P'.cLeft 2
    simpa [crossQ,Pi.smul_apply,smul_eq_mul,mul_comm] using he
  have ht1:P'.cLeft 1=0:=by
    have he:=congrFun hcolline (1:Fin 3)
    simpa [crossQ,Pi.smul_apply,smul_eq_mul] using he
  have hr1:P'.cRight 1-P'.cRight 0= -Q.C.x 5*P'.cRight 2:=S.primary_cross_row_relation hmax hx1 hr0
  have hta:P'.cLeft 0+Q.C.x 1*P'.cLeft 2=0:=by linear_combination ht0
  have hra:-P'.cRight 0+P'.cRight 1+Q.C.x 5*P'.cRight 2=0:=by linear_combination hr1
  have hx1':Q.C.x 1≠0:=by
    intro hx
    have hz:P'.cLeft 0=0:=by rw [ht0,hx,neg_zero,zero_mul]
    apply P'.coloopKnown_small_false {5,6} (by decide)
    intro j hj;fin_cases j <;>simp [coloopKnownSupport,knownBetaVector,hz,ht1,hx] at hj ⊢
  have hr0':P'.cRight 0≠0:=by
    intro hz
    have hrsol:P'.cRight 1+Q.C.x 5*P'.cRight 2=0:=by simpa [hz] using hra
    apply P'.coloopKnown_small_false {6,10} (by decide)
    intro j hj;fin_cases j <;>simp [coloopKnownSupport,knownBetaVector,hz,ht1,hta,hra,hrsol] at hj ⊢
  exact ⟨⟨P',⟨ht2,hr2,ht0,hr1,by rw [ht1,zero_mul],Or.inl hr0'⟩,hx1',hr0',hcolline,hc⟩⟩

end BothUnitShape
end VColoopData
end ExactTriangleChart
#print axioms ExactTriangleChart.VColoopData.BothUnitShape.cross_primary
end M3TwoTriangle
