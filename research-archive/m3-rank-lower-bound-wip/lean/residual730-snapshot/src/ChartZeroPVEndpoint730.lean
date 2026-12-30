import Chart730ZeroGeneral
import ExactPlaneSevenMixed
import PureOutsideMixedPoint
import ProjectedPairForbidden730
import Chart730OverlapScalars
/-! General chart0 exact-seven PV complementary endpoint. Only the
known literal outside quartet and its one arbitrary label are used. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartZero_PV_endpoint730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730ZeroGeneral T)
    (k:Fin 21) (hk:k∉({2,4,6,9,10,11,12}:Finset (Fin 21)))
    (E:MixedSeven T.rotate.rotate (insert k ({2,4,6,9,10,11}:Finset (Fin 21)))
      A1set vec0 vec1 ![1,1,0]):
    K∙E.t=K∙(vec2:Fin 3→K)∧E.l=4∧C.b≠0:=by
  classical
  let I₀:=insert k ({2,4,6,9,10,11}:Finset (Fin 21))
  have hs:activeSlice T.rotate (Matrix.vecMulVec E.t E.b)=insert E.l (I₀\A1set):=E.hsupport
  have hO:I₀\A1set={9,10,11,k}:=by
    ext i
    simp [I₀,A1set]
    have hk2:k≠2:=fun he=>hk (by simp [he])
    have hk4:k≠4:=fun he=>hk (by simp [he])
    have hk6:k≠6:=fun he=>hk (by simp [he])
    aesop
  rw [hO] at hs
  have ha(i:Fin 21) (hi:i∈({9,10,11,k}:Finset (Fin 21))):T.alpha (Matrix.vecMulVec E.t E.b) i≠0:=by
    have hh:i∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by rw [hs];exact Finset.mem_insert_of_mem hi
    simpa [activeSlice,MatrixTape.alpha] using hh
  have hal:T.alpha (Matrix.vecMulVec E.t E.b) E.l≠0:=by
    have hh:E.l∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by rw [hs];simp
    simpa [activeSlice,MatrixTape.alpha] using hh
  have h12:T.alpha (Matrix.vecMulVec E.t E.b) 12=0:=by
    by_contra hn
    have hh:12∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.alpha] using hn
    rw [hs] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · have hL:=E.hl
      rw [←he] at hL
      exact (by decide:12∉A1set) hL
    · have hk12:k≠12:=fun he=>hk (by simp [he])
      simpa [hk12,Ne.symm hk12] using hm
  have he0:E.t 0=0:=by simpa [dotProduct,Fin.sum_univ_three,vec0] using E.htplane
  have ha11:=ha 11 (by simp)
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U11] at ha11
  have hp2:E.b 2≠0:=by
    have hh:=left_ne_zero_of_mul ha11
    simpa [dotProduct,vec2,Fin.sum_univ_three] using hh
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U12] at h12
  have he1:E.t 1=0:=by
    have hh:= (mul_eq_zero.mp h12).resolve_left (by simpa [dotProduct,vec2,Fin.sum_univ_three] using hp2)
    simpa [dotProduct,vec1,Fin.sum_univ_three] using hh
  have he2:E.t 2≠0:=by
    intro hz;apply E.ht;funext j;fin_cases j <;> assumption
  have he:E.t=E.t 2•(vec2:Fin 3→K):=by
    funext j;fin_cases j <;> simp [vec2,he0,he1]
  have hline:K∙E.t=K∙(vec2:Fin 3→K):=by
    nth_rw 1 [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr he2) _
  have hb:C.b≠0:=by
    intro hb0
    have hL:activeSlice T.rotate (Matrix.vecMulVec vec1 ![1,1,0])=A1set:=C.stations.A1
    have hbank:activeU T.rotate A1set=pointBank vec1:=by
      rw [←hL];exact rankOne_support3_bank h.rotate vec1 ![1,1,0] vec1_ne730 v110_ne730 (by simp) (by rw [hL];decide)
    have hOld: T.V E.l∈pointBank vec1:=by rw [←hbank];exact activeU_mem T.rotate A1set _ E.hl
    have hOutside:T.V E.l∉pointBank E.t:=by
      intro hm
      have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) vec1 E.t vec1_ne730 E.ht (Ne.symm E.htline)
      have hz: T.V E.l=0:=Submodule.disjoint_def.mp hd _ hOld hm
      exact minimal_U_nonzero (exact_minimal21 h.rotate (by simp)) E.l hz
    have hnot:k∉A1set:=by
      intro hm
      apply hk
      simp [A1set] at hm
      rcases hm with rfl|rfl|rfl <;> decide
    apply pure_outside_mixed_point_impossible730 h.rotate (by simp) vec1 ![1,1,0] E.t E.b
      vec1_ne730 v110_ne730 E.ht A1set hL (by decide) E.l k E.hl hnot hal hOutside
    intro i hiL hiK
    by_cases hz:T.alpha (Matrix.vecMulVec E.t E.b) i=0
    · exact Or.inl hz
    · right
      have hh:i∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.alpha] using hz
      rw [hs] at hh
      have hi: i=9∨i=10∨i=11:=by simpa [hiL,hiK] using hh
      have heq:pointBank (Q:=Fin 3) E.t=pointBank (Q:=Fin 3) vec2:=by rw [pointBank,pointBank,hline]
      change T.V i∈pointBank E.t
      rw [heq]
      rcases hi with rfl|rfl|rfl
      · rw [C.V9];exact pointBank_outer730 _ _
      · rw [C.V10,hb0];exact pointBank_outer730 _ _
      · rw [C.V11];exact pointBank_outer730 _ _
  have hα10:=ha 10 (by simp)
  rw [alpha_outer_held730 _ _ _ _ _ _ C.U10] at hα10
  have hp1:E.b 1≠0:=by simpa [dotProduct,vec1,Fin.sum_univ_three] using left_ne_zero_of_mul hα10
  have hα4:T.alpha (Matrix.vecMulVec E.t E.b) 4≠0:=by
    rw [alpha_outer_held730 _ _ _ _ _ _ C.U4]
    have hh:dotProduct E.b vec1=E.b 1:=by simp [dotProduct,Fin.sum_univ_three,vec1]
    have hh':dotProduct (![0,1,-C.b]:Fin 3→K) E.t= -C.b*E.t 2:=by simp [dotProduct,Fin.sum_univ_three,he0,he1]
    rw [hh,hh']
    exact mul_ne_zero hp1 (mul_ne_zero (neg_ne_zero.mpr hb) he2)
  have hl4:E.l=4:=by
    have hh:4∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.alpha] using hα4
    rw [hs] at hh
    rcases Finset.mem_insert.mp hh with h|hh
    · exact h.symm
    · have hk4:k≠4:=fun he=>hk (by simp [he])
      exact False.elim (by simpa [hk4,Ne.symm hk4] using hh)
  exact ⟨hline,hl4,hb⟩

#print axioms chartZero_PV_endpoint730
end M3Low223
