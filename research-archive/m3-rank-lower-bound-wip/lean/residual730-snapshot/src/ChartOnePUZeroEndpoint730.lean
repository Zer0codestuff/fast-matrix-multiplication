import ChartZeroPVEndpoint730
import Chart730Incidence
/-! Final chart1 PU z=0 endpoint. Active label 11 and inactive 12 fix
the new projected column exactly; reciprocal purity then identifies
the mixed old label 3. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_PU_zero_endpoint730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (hz:C.z=0) (k:Fin 21) (hk:k∉({1,3,6,8,9,10,11,12}:Finset (Fin 21)))
    (E:MixedSeven T.reverse (insert k pu6set730) B1set vec1 ![1,0,1] vec1):
    K∙E.t=K∙(vec2:Fin 3→K)∧E.l=3∧1+C.a≠0:=by
  classical
  let S:=T.reverse
  let O:=(insert k pu6set730)\B1set
  have hO:O=({9,10,11,k}:Finset (Fin 21)):=by
    ext i
    simp [O,pu6set730,B1set]
    have hk1:k≠1:=fun he=>hk (by simp [he])
    have hk3:k≠3:=fun he=>hk (by simp [he])
    have hk8:k≠8:=fun he=>hk (by simp [he])
    aesop
  have hs:activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t)=insert E.l ({9,10,11,k}:Finset (Fin 21)):=by
    rw [←reverse_beta730]
    exact E.hsupport.trans (by rw [←hO])
  have ha(i:Fin 21) (hi:i∈({9,10,11,k}:Finset (Fin 21))):T.beta (Matrix.vecMulVec E.b E.t) i≠0:=by
    have hh:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t):=by
      rw [hs];exact Finset.mem_insert_of_mem hi
    simpa [activeSlice,MatrixTape.beta] using hh
  have h12:T.beta (Matrix.vecMulVec E.b E.t) 12=0:=by
    by_contra hn
    have hh:12∈activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t):=by simpa [activeSlice,MatrixTape.beta] using hn
    rw [hs] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · have hL:=E.hl;rw [←he] at hL;exact (by decide:12∉B1set) hL
    · have hk12:k≠12:=fun he=>hk (by simp [he])
      simpa [hk12,Ne.symm hk12] using hm
  have h1:E.t 1=0:=by simpa [dotProduct,Fin.sum_univ_three,vec1] using E.htplane
  have ha11:=ha 11 (by simp)
  rw [beta_outer_held730 _ _ _ _ _ _ C.V11] at ha11
  have hs0:E.b 0≠0:=by simpa [dotProduct,vec0,Fin.sum_univ_three] using left_ne_zero_of_mul ha11
  have ht2:E.t 2≠0:=by simpa [dotProduct,vec2,Fin.sum_univ_three] using right_ne_zero_of_mul ha11
  rw [beta_outer_held730 _ _ _ _ _ _ C.V12] at h12
  have ht0:E.t 0=0:=by
    have hh:= (mul_eq_zero.mp h12).resolve_left (by simpa [dotProduct,vec0,Fin.sum_univ_three] using hs0)
    simpa [dotProduct,Fin.sum_univ_three,h1,hz] using hh
  have he:E.t=E.t 2•(vec2:Fin 3→K):=by funext j;fin_cases j <;>simp [vec2,ht0,h1]
  have hline:K∙E.t=K∙(vec2:Fin 3→K):=by
    nth_rw 1 [he]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr ht2) _
  have hL:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,0,1] vec1)=B1set:=
    (reverse_beta730 T vec1 ![1,0,1]).trans C.stations.B1
  have hsup:activeSlice S.rotate.rotate (Matrix.vecMulVec E.t E.b)=insert E.l ({9,10,11,k}:Finset (Fin 21)):=by
    rw [reverse_beta730];exact hs
  have hOld:activeU S.rotate.rotate B1set=pointBank (![1,0,1]:Fin 3→K):=by
    rw [←hL]
    exact rankOne_support3_bank h.reverse.rotate.rotate ![1,0,1] vec1 v101_ne730 vec1_ne730 (by simp) (by rw [hL];decide)
  have hOutside:S.W E.l∉pointBank E.t:=by
    intro hm
    have hW:S.W E.l∈pointBank (![1,0,1]:Fin 3→K):=by rw [←hOld];exact activeU_mem S.rotate.rotate B1set _ E.hl
    have hd:=pointBank_disjoint_of_distinct (Q:=Fin 3) _ _ v101_ne730 E.ht (Ne.symm E.htline)
    have hz0:S.W E.l=0:=Submodule.disjoint_def.mp hd _ hW hm
    exact minimal_U_nonzero (exact_minimal21 h.reverse.rotate.rotate (by simp)) E.l hz0
  have hA:1+C.a≠0:=by
    intro hA0
    have hnot:k∉B1set:=by
      intro hm;apply hk
      simp [B1set] at hm
      rcases hm with rfl|rfl|rfl <;> decide
    have hal:S.beta (Matrix.vecMulVec E.t E.b) E.l≠0:=by
      have hh:E.l∈activeSlice S.rotate.rotate (Matrix.vecMulVec E.t E.b):=by rw [hsup];simp
      simpa [activeSlice,MatrixTape.beta] using hh
    apply pure_outside_mixed_point_impossible730 h.reverse.rotate.rotate (by simp) ![1,0,1] vec1 E.t E.b
      v101_ne730 vec1_ne730 E.ht B1set hL (by decide) E.l k E.hl hnot hal hOutside
    intro i hiL hiK
    change S.beta (Matrix.vecMulVec E.t E.b) i=0∨S.W i∈pointBank E.t
    by_cases hz0:S.beta (Matrix.vecMulVec E.t E.b) i=0
    · exact Or.inl hz0
    · right
      have hh:i∈activeSlice S.rotate.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.beta] using hz0
      rw [hsup] at hh
      have hi: i=9∨i=10∨i=11:=by simpa [hiL,hiK] using hh
      have heq:pointBank (Q:=Fin 3) E.t=pointBank (Q:=Fin 3) vec2:=by rw [pointBank,pointBank,hline]
      rw [heq]
      rcases hi with rfl|rfl|rfl
      · change (T.U 9).transpose∈pointBank vec2
        rw [C.U9,Matrix.transpose_vecMulVec]
        have hv:(![1+C.a,0,C.a]:Fin 3→K)=C.a•vec2:=by funext j;fin_cases j <;>simp [hA0,vec2]
        rw [hv]
        intro j;exact Submodule.mem_span_singleton.mpr ⟨vec0 j*C.a,by funext p;simp [Matrix.vecMulVec_apply];ring⟩
      · change (T.U 10).transpose∈pointBank vec2
        rw [C.U10,Matrix.transpose_vecMulVec];exact pointBank_outer730 _ _
      · change (T.U 11).transpose∈pointBank vec2
        rw [C.U11,hz,neg_zero,Matrix.transpose_vecMulVec];exact pointBank_outer730 _ _
  have hW9:S.W 9∈pointBank E.t⊔K∙S.W E.l:=by
    rw [←E.hWspan]
    exact activeU_mem S.rotate.rotate O 9 (by rw [hO];simp)
  have hW9':S.W 9∈pointBank (vec2:Fin 3→K)⊔K∙S.W E.l:=by
    simpa only [pointBank,hline] using hW9
  obtain ⟨A,hAmem,B,hB,hAB⟩:=Submodule.mem_sup.mp hW9'
  obtain ⟨x,hx⟩:=Submodule.mem_span_singleton.mp hB
  have hA0:∀j,A 0 j=0:=by
    intro j
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hAmem j)
    have hh:=congrFun hc 0
    simpa [vec2] using hh.symm
  have hEq:∀j,(1+C.a)*vec0 j=x*S.W E.l 0 j:=by
    intro j
    have hh:=congrFun (congrFun hAB 0) j
    rw [←hx] at hh
    change A 0 j+x*S.W E.l 0 j=T.U 9 j 0 at hh
    rw [hA0,C.U9] at hh
    simpa [Matrix.vecMulVec_apply,mul_comm] using hh.symm
  have hl3:E.l=3:=by
    have hl:=E.hl
    simp [B1set] at hl
    rcases hl with hL1|hL3|hL8
    · have hh:=hEq 0
      rw [hL1] at hh
      change (1+C.a)*vec0 0=x*T.U 1 0 0 at hh
      rw [C.U1] at hh
      exact False.elim (hA (by simpa [vec0,vec1,Matrix.vecMulVec_apply] using hh))
    · exact hL3
    · have hh:=hEq 1
      rw [hL8] at hh
      change (1+C.a)*vec0 1=x*T.U 8 1 0 at hh
      rw [C.U8] at hh
      have hx0:x=0:=by simpa [vec0,Matrix.vecMulVec_apply] using hh.symm
      have hh':=hEq 0
      rw [hx0,zero_mul] at hh'
      exact False.elim (hA (by simpa [vec0] using hh'))
  exact ⟨hline,hl3,hA⟩

#print axioms chartOne_PU_zero_endpoint730
end M3Low223
