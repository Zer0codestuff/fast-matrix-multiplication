import SevenOpposite627
import FourTestsThreeColumns627
import RankFiveSliceObstruction


/- Exact body of OppositeRepair627.lean; original imports hoisted. -/
/-! Corrected opposite-station incidence: an opposite shared label can lie in
the missed triple. The cut is already outside that triple, so the exact needed
guard is restricted to that exterior. The previously checked stronger
conditional records and lemmas are left immutable. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure OppositeData627R {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    (E:SixData627 D) where
  a:Vec3 K
  r:Vec3 K
  ha:a≠0
  hr:r≠0
  L:Finset (Fin 21)
  X:Fin 21
  hL:activeSlice S (Matrix.vecMulVec a r)=L
  hX:X∈L
  hXold:X∈assigned627
  hcross:dotProduct P.r P.t'≠0
  hComplement:∀i∈assigned627,i∉P.I5→i∉P.L→i∉P.Lother→i∉P.C2→i=X
  hExtras:∀i∈D.O,i∉L
  hOtherCover:∀i∈L,i≠X→i∉P.Lmiss→i∈P.Lother∨i∈P.C2
  hAxis:dotProduct r (vec2:Vec3 K)=0
  hRow:dotProduct P.r1 a=0

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) (A:OppositeData627R E)

theorem cut_not_I5R (i:Fin 21) (hi:i∈Q.cut):i∉P.I5:=by
  rw [D.hO]
  intro hm
  rcases Finset.mem_union.mp hm with hm|hm
  · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2 hm
  · exact (Finset.mem_sdiff.mp hi).2 hm

theorem cut_known_is_XR (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (i:Fin 21) (hi:i∈Q.cut) (hiA:i∈assigned627):i=A.X:=by
  have hiI:i∈P.I:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
  apply A.hComplement _ hiA (Q.cut_not_I5R i hi)
  · intro hm;exact Finset.disjoint_left.mp P.old_disjoint hm hiI
  · intro hm;exact Finset.disjoint_left.mp (P.other_misses_plane h A.hcross) hm hiI
  · intro hm;exact Q.covered_missing_excluded h hcov i hiI hm

theorem cut_if_X_absentR (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (hx:A.X∉Q.cut):
    Q.cut⊆unknown627:=by
  intro i hi
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hiA
  exact hx ((Q.cut_known_is_XR A h hcov i hi hiA)▸hi)

theorem cut_if_X_presentR (h:S.BrentExact) (hcov:Q.M.l=E.l1∨Q.M.l=E.l2)
    (hx:A.X∈Q.cut):
    ∃j∈unknown627,Q.cut={A.X,j}:=by
  classical
  have hc:(Q.cut.erase A.X).card=1:=by rw [Finset.card_erase_of_mem hx,Q.cut_card]
  obtain ⟨j,hj⟩:=Finset.card_eq_one.mp hc
  have hj':j∈Q.cut.erase A.X:=by rw [hj];simp
  have hju:j∈unknown627:=by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hm
    exact (Finset.mem_erase.mp hj').1 (Q.cut_known_is_XR A h hcov j (Finset.mem_erase.mp hj').2 hm)
  exact ⟨j,hju,by rw [←Finset.insert_erase hx,hj]⟩


end SevenBase627

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) (A:OppositeData627R E)

theorem opposite_nonzero_on_new_bankR (h:S.BrentExact) (hn:dotProduct A.r Q.M.t≠0):
    ∃i∈P.I\P.Lmiss,i∈A.L:=by
  classical
  by_contra! hno
  let C:=Matrix.vecMulVec A.a A.r
  let F:=tracePairLin C
  have hker:activeU S.rotate.rotate (P.I\P.Lmiss)≤LinearMap.ker F:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change S.gamma C i.val=0
    by_contra hn'
    have hm:i.val∈activeSlice S C:=by
      simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hn'
    exact hno i.val i.property (A.hL▸hm)
  have ht:pointBank Q.M.t≤activeU S.rotate.rotate (P.I\P.Lmiss):=by
    rw [Q.M.hWspan];exact le_sup_left
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord A.ha
  let s:Vec3 K:=Pi.single j 1
  have hs:dotProduct s A.a≠0:=by simpa [s,dotProduct_comm,single_dotProduct] using hj
  have hz:=hker (ht (pointBank_outer730 Q.M.t s))
  change tracePairLin (Matrix.vecMulVec A.a A.r) (Matrix.vecMulVec Q.M.t s)=0 at hz
  rw [trace_outer_outer627] at hz
  exact (mul_ne_zero hn hs) hz

theorem f_native_cutR (h:S.BrentExact) (h1:Q.M.l=E.l1)
    (hn:dotProduct A.r Q.M.t≠0):
    ∃j∈unknown627,Q.cut={A.X,j}:=by
  obtain ⟨i,hi,hiL⟩:=Q.opposite_nonzero_on_new_bankR A h hn
  have hiD:i∉D.O:=fun hm=>A.hExtras _ hm hiL
  have hic:i∈Q.cut:=Finset.mem_sdiff.mpr ⟨hi,hiD⟩
  have hiI:i∈P.I:=(Finset.mem_sdiff.mp hi).1
  have he:i=A.X:=by
    by_contra hn'
    rcases A.hOtherCover i hiL hn' (Finset.mem_sdiff.mp hi).2 with hh|h'
    · exact Finset.disjoint_left.mp (P.other_misses_plane h A.hcross) hh hiI
    · exact Q.covered_missing_excluded h (Or.inl h1) i hiI h'
  exact Q.cut_if_X_presentR A h (Or.inl h1) (he▸hic)

include A in
theorem e_native_cutR (h:S.BrentExact) (h2:Q.M.l=E.l2)
    (ht:K∙Q.M.t=K∙(vec2:Vec3 K)):
    Q.cut⊆unknown627:=by
  classical
  let C:=Matrix.vecMulVec A.a A.r
  let F:=tracePairLin C
  have hcol:pointBank Q.M.t≤LinearMap.ker F:=by
    rw [pointBank_line_eq627 _ _ ht]
    intro W hW
    obtain ⟨s,hs⟩:=pointBank_outer_exists vec2 W hW
    change tracePairLin C W=0
    rw [hs,show C=Matrix.vecMulVec A.a A.r from rfl,trace_outer_outer627,A.hAxis,zero_mul]
  have hl:Q.M.l∈activeSlice S.rotate (Matrix.vecMulVec P.a1 P.r1):=by
    rw [P.hC1,h2];exact E.hl2C1
  obtain ⟨c,hc,hW⟩:=Q.covered_Wmixed_literal h P.a1 P.r1 P.ha1 P.hr1
    (by rw [P.hC1];exact P.hC13) hl
  have hr:S.W Q.M.l∈LinearMap.ker F:=by
    change tracePairLin C (S.W Q.M.l)=0
    rw [hW,show C=Matrix.vecMulVec A.a A.r from rfl,trace_outer_outer627]
    simp [smul_dotProduct,A.hRow]
  have hker:activeU S.rotate.rotate (P.I\P.Lmiss)≤LinearMap.ker F:=by
    rw [Q.M.hWspan]
    exact sup_le hcol ((Submodule.span_singleton_le_iff_mem _ _).mpr hr)
  apply Q.cut_if_X_absentR A h (Or.inr h2)
  intro hx
  have he:=hker (activeU_mem S.rotate.rotate _ A.X (Finset.mem_sdiff.mp hx).1)
  have hz:S.gamma C A.X=0:=he
  apply (show S.gamma C A.X≠0 from by
    have hm:A.X∈activeSlice S C:=A.hL.symm▸A.hX
    simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using hm) hz

end SevenBase627

#print axioms SevenBase627.f_native_cutR
#print axioms SevenBase627.e_native_cutR
end M3Low627

/- Exact body of ModeData627.lean; original imports hoisted. -/
/-! Native extra directions and opposite test. A single scalar
controls whether the mixed slot is a covered overlap. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

structure ModeData627 {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (A:OppositeData627R E) where
  v:Vec3 K
  r:Vec3 K
  s:Vec3 K
  param:K
  hv:v 2≠0
  hr:r≠0
  hs:s≠0
  he:S.W E.e=Matrix.vecMulVec vec2 r
  hf:S.W E.f=Matrix.vecMulVec v s
  hZero:K∙v=K∙(vec2:Vec3 K)↔param=0
  hOpp:dotProduct A.r v≠0↔param≠0

theorem scalar_axis_line627 (v:Vec3 K) (h2:v 2=1) (h0:v 0=0) (h1:v 1=0):
    K∙v=K∙(vec2:Vec3 K):=by
  have he:v=vec2:=by funext j;fin_cases j <;> simp [vec2,h0,h1,h2]
  rw [he]

theorem axis_line_zero_coord627 (v:Vec3 K) (h:K∙v=K∙(vec2:Vec3 K)) (j:Fin 3) (hj:j≠2):
    v j=0:=by
  have hm:v∈K∙(vec2:Vec3 K):=by rw [←h];exact Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  rw [←hc,Pi.smul_apply,smul_eq_mul]
  have hv:(vec2:Vec3 K) j=0:=by fin_cases j <;> simp [vec2] at hj ⊢
  rw [hv,mul_zero]

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E) {A:OppositeData627R E} (N:ModeData627 A)

theorem covered_iff_param (h:S.BrentExact):
    (Q.M.l=E.l1∨Q.M.l=E.l2)↔N.param≠0:=by
  exact (Q.mixed_is_covered_iff_axes h N.v N.r N.s (fun hz=>N.hv (congrFun hz 2)) N.hr N.hs N.he N.hf).trans (not_congr N.hZero)

theorem param_zero_axis (h:S.BrentExact) (hn:N.param=0):
    K∙Q.M.t=K∙(vec2:Vec3 K):=by
  have hnot:Q.M.l≠E.l1:=fun he=>(Q.covered_iff_param N h).mp (Or.inl he) hn
  exact Q.bare_mixed_forces_axis h N.r N.hr N.he
    ⟨hnot,fun he=>(Q.covered_iff_param N h).mp (Or.inr he) hn⟩

include N in
theorem e_native_result (h:S.BrentExact) (h2:Q.M.l=E.l2):
    K∙Q.M.t=K∙(vec2:Vec3 K) ∧ Q.cut⊆unknown627:=by
  have hline:K∙Q.M.t=K∙(vec2:Vec3 K):=(Q.pure_e_iff_line h N.r N.hr N.he).mp
    (fun he=>E.hlne (he.symm.trans h2))
  exact ⟨hline,Q.e_native_cutR A h h2 hline⟩

theorem f_native_result (h:S.BrentExact) (h1:Q.M.l=E.l1):
    K∙Q.M.t=K∙N.v ∧ ∃j∈unknown627,Q.cut={A.X,j}:=by
  have hline:K∙Q.M.t=K∙N.v:=(Q.pure_f_iff_line h N.v N.s
    (fun hz=>N.hv (congrFun hz 2)) N.hs N.hf).mp
      (fun he=>E.hlne (h1.symm.trans he))
  have hp:N.param≠0:=(Q.covered_iff_param N h).mp (Or.inl h1)
  have hn:dotProduct A.r N.v≠0:=N.hOpp.mpr hp
  have ht:Q.M.t∈K∙N.v:=by rw [←hline];exact Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ht
  have hc0:c≠0:=by intro hz;apply Q.M.ht;simpa [hz] using hc.symm
  have he:dotProduct A.r Q.M.t≠0:=by rw [←hc,dotProduct_smul];exact mul_ne_zero hc0 hn
  exact ⟨hline,Q.f_native_cutR A h h1 he⟩

end SevenBase627
#print axioms scalar_axis_line627
#print axioms axis_line_zero_coord627
#print axioms SevenBase627.covered_iff_param
#print axioms SevenBase627.param_zero_axis
#print axioms SevenBase627.e_native_result
#print axioms SevenBase627.f_native_result
end M3Low627

/- Exact body of ModeChart627.lean; original imports hoisted. -/
/-! Four concrete opposite-station and native-extra records. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def oppositeA0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):OppositeData627R (sixA0_data627 C):=by
  classical
  refine {
    a:=p1_627, r:=vec1, ha:=p1_ne730, hr:=frame_vec1_ne730, L:=A1set627, X:=7,
    hL:=?_,hX:=by decide,hXold:=by decide,
    hcross:=by change dotProduct (vec0:Vec3 K) (vec0:Vec3 K)≠0; simp [dotProduct,Fin.sum_univ_three,vec0,vec1],
    hComplement:=?_,hExtras:=?_,hOtherCover:=?_,hAxis:=?_,hRow:=?_ }
  · change activeSlice T.reverse (Matrix.vecMulVec p1_627 vec1)=A1set627
    rw [reverse_alpha730];exact C.stations.A1
  · change ∀i∈assigned627,i∉I5A0627→i∉A0set627→i∉B1set627→i∉C1set627→i=7
    decide
  · change ∀i∈({10,12}:Finset (Fin 21)),i∉A1set627
    decide
  · change ∀i∈A1set627,i≠7→i∉B0set627→i∈B1set627∨i∈C1set627
    decide
  · change dotProduct (vec1:Vec3 K) (vec2:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2]
  · change dotProduct (vec2:Vec3 K) (p1_627:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]

noncomputable def modeA0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):ModeData627 (oppositeA0_data627 C):=by
  classical
  let v:Vec3 K:=![0,-C.p.z10,1]
  refine ⟨v,vec0,vec2,C.p.z10,by simp [v],frame_vec0_ne730,frame_vec2_ne730,?_,?_,?_,?_⟩
  · change (T.U 10).transpose=Matrix.vecMulVec vec2 vec0
    rw [C.U 10 (by decide)]
    ext i j;fin_cases i <;> fin_cases j <;> simp [Utable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,vec0,vec2]
  · change (T.U 12).transpose=Matrix.vecMulVec v vec2
    rw [C.U 12 (by decide)]
    ext i j;fin_cases i <;> fin_cases j <;> simp [Utable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,v,vec1,vec2]
  · constructor
    · intro he;have hz:=axis_line_zero_coord627 v he 1 (by decide)
      simpa [v] using hz
    · intro hz;apply scalar_axis_line627 v <;> simp [v,hz]
  · change dotProduct (vec1:Vec3 K) v≠0↔C.p.z10≠0
    simp [v,dotProduct,Fin.sum_univ_three,vec0,vec1]

#print axioms oppositeA0_data627
#print axioms modeA0_data627

noncomputable def oppositeA1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):OppositeData627R (sixA1_data627 C):=by
  classical
  refine {
    a:=p0_627, r:=vec0, ha:=p0_ne627, hr:=frame_vec0_ne730, L:=A0set627, X:=6,
    hL:=?_,hX:=by decide,hXold:=by decide,
    hcross:=by change dotProduct (vec1:Vec3 K) (vec1:Vec3 K)≠0; simp [dotProduct,Fin.sum_univ_three,vec0,vec1],
    hComplement:=?_,hExtras:=?_,hOtherCover:=?_,hAxis:=?_,hRow:=?_ }
  · change activeSlice T.reverse (Matrix.vecMulVec p0_627 vec0)=A0set627
    rw [reverse_alpha730];exact C.stations.A0
  · change ∀i∈assigned627,i∉I5A1627→i∉A1set627→i∉B0set627→i∉C2set627→i=6
    decide
  · change ∀i∈({10,11}:Finset (Fin 21)),i∉A0set627
    decide
  · change ∀i∈A0set627,i≠6→i∉B1set627→i∈B0set627∨i∈C2set627
    decide
  · change dotProduct (vec0:Vec3 K) (vec2:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2]
  · change dotProduct (vec1:Vec3 K) (p0_627:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]

noncomputable def modeA1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):ModeData627 (oppositeA1_data627 C):=by
  classical
  let v:Vec3 K:=![-C.p.z7,0,1]
  refine ⟨v,vec0,vec1,C.p.z7,by simp [v],frame_vec0_ne730,frame_vec1_ne730,?_,?_,?_,?_⟩
  · change (T.U 10).transpose=Matrix.vecMulVec vec2 vec0
    rw [C.U 10 (by decide)]
    ext i j;fin_cases i <;> fin_cases j <;> simp [Utable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,vec0,vec2]
  · change (T.U 11).transpose=Matrix.vecMulVec v vec1
    rw [C.U 11 (by decide)]
    ext i j;fin_cases i <;> fin_cases j <;> simp [Utable627,Matrix.transpose_apply,Matrix.vecMulVec_apply,v,vec1,vec2]
  · constructor
    · intro he;have hz:=axis_line_zero_coord627 v he 0 (by decide)
      simpa [v] using hz
    · intro hz;apply scalar_axis_line627 v <;> simp [v,hz]
  · change dotProduct (vec0:Vec3 K) v≠0↔C.p.z7≠0
    simp [v,dotProduct,Fin.sum_univ_three,vec0,vec1]

#print axioms oppositeA1_data627
#print axioms modeA1_data627

noncomputable def oppositeB0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):OppositeData627R (sixB0_data627 C):=by
  classical
  refine {
    a:=vec1, r:=vec0, ha:=frame_vec1_ne730, hr:=frame_vec0_ne730, L:=B1set627, X:=9,
    hL:=?_,hX:=by decide,hXold:=by decide,
    hcross:=by change dotProduct (vec1:Vec3 K) (vec1:Vec3 K)≠0; simp [dotProduct,Fin.sum_univ_three,vec0,vec1],
    hComplement:=?_,hExtras:=?_,hOtherCover:=?_,hAxis:=?_,hRow:=?_ }
  · change activeSlice T.rotate.rotate (Matrix.vecMulVec vec1 vec0)=B1set627
    exact C.stations.B1
  · change ∀i∈assigned627,i∉I5B0627→i∉B0set627→i∉A1set627→i∉C1set627→i=9
    decide
  · change ∀i∈({10,12}:Finset (Fin 21)),i∉B1set627
    decide
  · change ∀i∈B1set627,i≠9→i∉A0set627→i∈A1set627∨i∈C1set627
    decide
  · change dotProduct (vec0:Vec3 K) (vec2:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2]
  · change dotProduct (vec0:Vec3 K) (vec1:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]

noncomputable def modeB0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):ModeData627 (oppositeB0_data627 C):=by
  classical
  let v:Vec3 K:=![C.p.z8,0,1]
  refine ⟨v,vecJ,vec0,C.p.z8,by simp [v],vecJ_ne730,frame_vec0_ne730,?_,?_,?_,?_⟩
  · change T.V 10=Matrix.vecMulVec vec2 vecJ
    rw [C.V 10 (by decide)] <;> rfl
  · change T.V 12=Matrix.vecMulVec v vec0
    rw [C.V 12 (by decide)] <;> rfl
  · constructor
    · intro he;have hz:=axis_line_zero_coord627 v he 0 (by decide)
      simpa [v] using hz
    · intro hz;apply scalar_axis_line627 v <;> simp [v,hz]
  · change dotProduct (vec0:Vec3 K) v≠0↔C.p.z8≠0
    simp [v,dotProduct,Fin.sum_univ_three,vec0,vec1]

#print axioms oppositeB0_data627
#print axioms modeB0_data627

noncomputable def oppositeB1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):OppositeData627R (sixB1_data627 C):=by
  classical
  refine {
    a:=vec0, r:=vec1, ha:=frame_vec0_ne730, hr:=frame_vec1_ne730, L:=B0set627, X:=8,
    hL:=?_,hX:=by decide,hXold:=by decide,
    hcross:=by change dotProduct (vec0:Vec3 K) (vec0:Vec3 K)≠0; simp [dotProduct,Fin.sum_univ_three,vec0,vec1],
    hComplement:=?_,hExtras:=?_,hOtherCover:=?_,hAxis:=?_,hRow:=?_ }
  · change activeSlice T.rotate.rotate (Matrix.vecMulVec vec0 vec1)=B0set627
    exact C.stations.B0
  · change ∀i∈assigned627,i∉I5B1627→i∉B1set627→i∉A0set627→i∉C2set627→i=8
    decide
  · change ∀i∈({10,11}:Finset (Fin 21)),i∉B0set627
    decide
  · change ∀i∈B0set627,i≠8→i∉A1set627→i∈A0set627∨i∈C2set627
    decide
  · change dotProduct (vec1:Vec3 K) (vec2:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2]
  · change dotProduct (vec1:Vec3 K) (vec0:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]

noncomputable def modeB1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):ModeData627 (oppositeB1_data627 C):=by
  classical
  let v:Vec3 K:=![0,C.p.z5,1]
  refine ⟨v,vecJ,vec1,C.p.z5,by simp [v],vecJ_ne730,frame_vec1_ne730,?_,?_,?_,?_⟩
  · change T.V 10=Matrix.vecMulVec vec2 vecJ
    rw [C.V 10 (by decide)] <;> rfl
  · change T.V 11=Matrix.vecMulVec v vec1
    rw [C.V 11 (by decide)] <;> rfl
  · constructor
    · intro he;have hz:=axis_line_zero_coord627 v he 1 (by decide)
      simpa [v] using hz
    · intro hz;apply scalar_axis_line627 v <;> simp [v,hz]
  · change dotProduct (vec1:Vec3 K) v≠0↔C.p.z5≠0
    simp [v,dotProduct,Fin.sum_univ_three,vec0,vec1]

#print axioms oppositeB1_data627
#print axioms modeB1_data627
end M3Low627

/- Exact body of NearSupport627.lean; original imports hoisted. -/
/-! Final cross-matched obstruction: two independent physical rank-one
tests with five-term supports at distance one. No pencil classification. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem activeSlice_nonzero_scale627 {T:Tape730 (K:=K)} (C:M3Low223.Mat3 (K:=K)) (s:K) (hs:s≠0):
    activeSlice T (s•C)=activeSlice T C:=by
  classical
  ext i
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  have he: T.gamma (s•C) i=s*T.gamma C i:=by
    change T.gammaLin (s•C) i=s*T.gammaLin C i
    rw [map_smul];rfl
  rw [he,mul_ne_zero_iff]
  exact ⟨fun h=>h.2,fun h=>⟨hs,h⟩⟩

theorem activeSlice_outer_line627 {T:Tape730 (K:=K)} (a b r s:Vec3 K)
    (ha:a≠0) (hb:b≠0) (hr:r≠0) (hs:s≠0)
    (hab:K∙a=K∙b) (hrs:K∙r=K∙s):
    activeSlice T (Matrix.vecMulVec a r)=activeSlice T (Matrix.vecMulVec b s):=by
  have ha':a∈K∙b:=by rw [←hab];exact Submodule.mem_span_singleton_self _
  have hr':r∈K∙s:=by rw [←hrs];exact Submodule.mem_span_singleton_self _
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ha'
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hr'
  have hc0:c≠0:=by intro hz;apply ha;simpa [hz] using hc.symm
  have hd0:d≠0:=by intro hz;apply hr;simpa [hz] using hd.symm
  rw [←hc,←hd,scaled_outer730,activeSlice_nonzero_scale627 _ _ (mul_ne_zero hc0 hd0)]

theorem activeU_subset627 (T:Tape730 (K:=K)) {G H:Finset (Fin 21)} (h:G⊆H):
    activeU T G≤activeU T H:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact activeU_mem T H i.val (h i.property)

theorem activeU_union_gap627 (T:Tape730 (K:=K)) (G H:Finset (Fin 21)):
    Module.finrank K (activeU T (G∪H))≤Module.finrank K (activeU T G)+(H\G).card:=by
  classical
  have he:activeU T (G∪H)=activeU T G⊔activeU T (H\G):=by
    change labelSpan (K:=K) T.U (G∪H)=labelSpan (K:=K) T.U G⊔labelSpan (K:=K) T.U (H\G)
    rw [←labelSpan_union]
    congr 1
    ext i
    simp <;> tauto
  rw [he]
  have hspan:=Submodule.finrank_sup_add_finrank_inf_eq (activeU T G) (activeU T (H\G))
  have hcard:=finrank_range_le_card (R:=K) (fun i:{j // j∈H\G}=>T.U i.val)
  rw [Fintype.card_coe] at hcard
  change Module.finrank K (activeU T (H\G))≤(H\G).card at hcard
  omega

theorem two_five_distinct_col627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a b r s:Vec3 K) (ha:a≠0) (hb:b≠0) (hr:r≠0) (hs:s≠0) (hne:K∙a≠K∙b)
    (h5:(activeSlice T (Matrix.vecMulVec a r)).card=5)
    (h5':(activeSlice T (Matrix.vecMulVec b s)).card=5)
    (h6:(activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec b s)).card≤6):False:=by
  classical
  let G:=activeSlice T (Matrix.vecMulVec a r)
  let H:=activeSlice T (Matrix.vecMulVec b s)
  have hG:G.card=5:=h5
  have hH:H.card=5:=h5'
  have hGH:(G∪H).card≤6:=h6
  have hle:pointBank a⊔pointBank b≤activeU T (G∪H):=sup_le
    ((pointBank_le_activeU h a r hr).trans (activeU_subset627 T Finset.subset_union_left))
    ((pointBank_le_activeU h b s hs).trans (activeU_subset627 T Finset.subset_union_right))
  have hd:=Submodule.finrank_mono hle
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Fin 3) a) (pointBank b)
  rw [(pointBank_disjoint_of_distinct (Q:=Fin 3) a b ha hb hne).eq_bot,finrank_bot,
    pointBank_finrank a ha,pointBank_finrank b hb,Fintype.card_fin] at hdim
  have hgap:=activeU_union_gap627 T G H
  have hu:(H\G).card≤1:=by
    have hh:Disjoint G (H\G):=Finset.disjoint_sdiff
    have he:G∪(H\G)=G∪H:=by ext i;simp <;> tauto
    have hsum:=Finset.card_union_of_disjoint hh
    rw [he,hG] at hsum
    omega
  have hU:5≤Module.finrank K (activeU T G):=by omega
  have hSyl:=native_slice_sylvester h (Matrix.vecMulVec a r)
  change Module.finrank K (activeU T G)+Module.finrank K (activeV T G)≤G.card+
    Fintype.card (Fin 3)*Module.finrank K (Matrix.vecMulVec a r).mulVecLin.range at hSyl
  rw [hG,outer_range_eq_point a r hr,finrank_span_singleton ha,Fintype.card_fin] at hSyl
  have hrow:rowOnlyBank (K∙r)≤activeV T G:=native_rowbank_le_activeV730 h a r ha
  have hEq:rowOnlyBank (K∙r)=activeV T G:=by
    apply Submodule.eq_of_le_of_finrank_le hrow
    rw [rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin]
    omega
  have hcap:=exact_point_capacity3 h.reverse.rotate (by simp) r hr G (by
    intro i hi j
    have hv:T.V i∈activeV T G:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    rw [←hEq] at hv
    exact hv j)
  omega

theorem two_five_distinct_row627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a b r s:Vec3 K) (ha:a≠0) (hb:b≠0) (hr:r≠0) (hs:s≠0) (hne:K∙r≠K∙s)
    (h5:(activeSlice T (Matrix.vecMulVec a r)).card=5)
    (h5':(activeSlice T (Matrix.vecMulVec b s)).card=5)
    (h6:(activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec b s)).card≤6):False:=by
  apply two_five_distinct_col627 h.reverse.rotate r s a b hr hs ha hb hne
  · rw [activeSlice_reverse_rotate_outer];exact h5
  · rw [activeSlice_reverse_rotate_outer];exact h5'
  · rw [activeSlice_reverse_rotate_outer,activeSlice_reverse_rotate_outer];exact h6

theorem two_distinct_five_union_six627 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a b r s:Vec3 K) (ha:a≠0) (hb:b≠0) (hr:r≠0) (hs:s≠0)
    (hneq:activeSlice T (Matrix.vecMulVec a r)≠activeSlice T (Matrix.vecMulVec b s))
    (h5:(activeSlice T (Matrix.vecMulVec a r)).card=5)
    (h5':(activeSlice T (Matrix.vecMulVec b s)).card=5)
    (h6:(activeSlice T (Matrix.vecMulVec a r)∪activeSlice T (Matrix.vecMulVec b s)).card≤6):False:=by
  by_cases hcol:K∙a=K∙b
  · by_cases hrow:K∙r=K∙s
    · exact hneq (activeSlice_outer_line627 a b r s ha hb hr hs hcol hrow)
    · exact two_five_distinct_row627 h a b r s ha hb hr hs hrow h5 h5' h6
  · exact two_five_distinct_col627 h a b r s ha hb hr hs hcol h5 h5' h6

#print axioms activeSlice_nonzero_scale627
#print axioms activeSlice_outer_line627
#print axioms two_five_distinct_col627
#print axioms two_five_distinct_row627
#print axioms two_distinct_five_union_six627
end M3Low627
