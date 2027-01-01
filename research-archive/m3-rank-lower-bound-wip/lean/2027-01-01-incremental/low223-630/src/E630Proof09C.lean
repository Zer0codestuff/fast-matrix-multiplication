import E630Proof09B


/- Exact body of ACTerminal630.lean; imports hoisted. -/
/-! Final omitted-selector contradiction by five native AC contractions.
All source-only until actual future serial build. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem ac_remove_omitted630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (j:Fin 5) (F:Finset (Fin 21)) (hh:S.h∉F)
    (hknown:∀i∈terminalKnown630,i∉insert S.h F→
      acGammaKnown630 C.p j i=0∨T.alpha (selA630 S) i=0):
    (∑i∈F,acCoeff630 S j i•T.V i)∈pointBank S.theta:=by
  have he:=ac_restrict630 S j (insert S.h F)
    (ac_known_zero_outside630 S j _ (Finset.mem_insert_self _ _) hknown)
  rw [Finset.sum_insert hh] at he
  have hm:acCoeff630 S j S.h•T.V S.h+(∑i∈F,acCoeff630 S j i•T.V i)∈pointBank S.theta:=by
    rw [he];exact ac_native_point630 S j
  exact mem_cancel_left630 hm (Submodule.smul_mem _ _ (ac_first630 S))

theorem alpha56_zero630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):
    T.alpha (selA630 S) 5=0∧T.alpha (selA630 S) 6=0:=by
  have hn5:=omitted_ne_assigned630 S 5 (by decide)
  have hn6:=omitted_ne_assigned630 S 6 (by decide)
  have hnot:S.h∉({5,6}:Finset (Fin 21)):=by simp [hn5,hn6]
  have hm:=ac_remove_omitted630 S 1 {5,6} hnot (by
    intro i hi hn
    fin_cases i <;> simp [terminalKnown630,acGammaKnown630] at hi hn ⊢)
  simp [Finset.sum_insert] at hm
  let V:=acCoeff630 S 1 5•T.V 5+acCoeff630 S 1 6•T.V 6
  have hp:V∈pointBank (Q:=Fin 3) (vec0:Vec3 K):=by
    dsimp [V]
    rw [C.V 5 (by decide),C.V 6 (by decide)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (pointBank_outer730 _ _))
      (Submodule.smul_mem _ _ (pointBank_outer730 _ _))
  have hV0:V=0:=Submodule.disjoint_def.mp
    (pointBank_disjoint_of_distinct _ _ S.thetaNZ frame_vec0_ne730 (selector_nonold630 S).1) V hm hp
  have hγ5:=ac_gamma_known630 C 1 5 (by decide)
  have hγ6:=ac_gamma_known630 C 1 6 (by decide)
  have he6:=congrFun (congrFun hV0 0) 2
  simp [V,acCoeff630,C.V 5 (by decide),C.V 6 (by decide),Vtable630,
    hγ5,hγ6,acGammaKnown630,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vec0] at he6
  have h6:T.alpha (selA630 S) 6=0:=by
    first | exact he6 | linear_combination he6 | linear_combination -he6
  have he5:=congrFun (congrFun hV0 0) 0
  simp [V,acCoeff630,C.V 5 (by decide),C.V 6 (by decide),Vtable630,
    hγ5,hγ6,acGammaKnown630,Matrix.vecMulVec_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vec0,h6] at he5
  have hh5:(-C.p.z1)*T.alpha (selA630 S) 5=0:=by
    first | linear_combination he5 | linear_combination -he5 | simpa [mul_eq_zero] using he5
  exact ⟨(mul_eq_zero.mp hh5).resolve_left (neg_ne_zero.mpr (chart_z1_ne630 C)),h6⟩

theorem alpha7_zero630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):
    T.alpha (selA630 S) 7=0:=by
  have hn7:=omitted_ne_assigned630 S 7 (by decide)
  have hnot:S.h∉({7}:Finset (Fin 21)):=by simp [hn7]
  have hm:=ac_remove_omitted630 S 2 {7} hnot (by
    intro i hi hn
    fin_cases i <;>simp [terminalKnown630,acGammaKnown630] at hi hn ⊢)
  simp at hm
  have hp:acCoeff630 S 2 7•T.V 7∈pointBank (Q:=Fin 3) (vec1:Vec3 K):=by
    rw [C.V 7 (by decide)]
    exact Submodule.smul_mem _ _ (pointBank_outer730 _ _)
  have he:=Submodule.disjoint_def.mp
    (pointBank_disjoint_of_distinct _ _ S.thetaNZ frame_vec1_ne730 (selector_nonold630 S).2) _ hm hp
  have hγ:=ac_gamma_known630 C 2 7 (by decide)
  have hh:=congrFun (congrFun he 1) 2
  simpa [acCoeff630,hγ,acGammaKnown630,C.V 7 (by decide),Vtable630,Matrix.vecMulVec_apply,
    Matrix.smul_apply,smul_eq_mul,vec1] using hh

theorem selector_theta630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):
    S.theta 1≠0∧S.theta=(S.theta 1)•(![C.p.z8,1,C.p.z9]:Vec3 K):=by
  have h5:=(alpha56_zero630 S).1
  simp only [selA630,MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate] at h5
  rw [C.U 5 (by decide)] at h5
  simp [Utable630,Matrix.vecMulVec_apply,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three,vec2,S.hz] at h5
  have h0:S.theta 0=C.p.z8*S.theta 1:=by linear_combination h5
  have hEq:S.theta=(S.theta 1)•(![C.p.z8,1,C.p.z9]:Vec3 K):=by
    funext j;fin_cases j <;>simp [Pi.smul_apply,smul_eq_mul,h0,S.hz,mul_comm]
  exact ⟨fun hz=>S.thetaNZ (by rw [hEq,hz,zero_smul]),hEq⟩

theorem V2_in_selector630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):
    T.V 2∈pointBank S.theta:=by
  obtain ⟨hn,he⟩:=selector_theta630 S
  rw [C.V 2 (by decide)]
  change Matrix.vecMulVec (![C.p.z8,1,C.p.z9]:Vec3 K) vec0∈pointBank S.theta
  intro j
  have hv:(![C.p.z8,1,C.p.z9]:Vec3 K)∈K∙S.theta:=by
    apply (Submodule.smul_mem_iff _ hn).mp
    rw [←he];exact Submodule.mem_span_singleton_self _
  have he:(fun k=>Matrix.vecMulVec (![C.p.z8,1,C.p.z9]:Vec3 K) vec0 k j)=
      (vec0 j:K)•(![C.p.z8,1,C.p.z9]:Vec3 K):=by
    funext k;simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change (fun k=>Matrix.vecMulVec (![C.p.z8,1,C.p.z9]:Vec3 K) vec0 k j)∈K∙S.theta
  rw [he]
  exact Submodule.smul_mem _ _ hv

theorem V8_in_selector630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (hα:T.alpha (selA630 S) 8≠0):T.V 8∈pointBank S.theta:=by
  obtain ⟨h5,h6⟩:=alpha56_zero630 S
  have h7:=alpha7_zero630 S
  have hn2:=omitted_ne_assigned630 S 2 (by decide)
  have hn8:=omitted_ne_assigned630 S 8 (by decide)
  have hm:=ac_remove_omitted630 S 3 {2,8} (by simp [hn2,hn8]) (by
    intro i hi hn
    fin_cases i <;>simp [terminalKnown630,acGammaKnown630,h5,h6,h7] at hi hn ⊢)
  simp [Finset.sum_insert] at hm
  have hp:acCoeff630 S 3 2•T.V 2∈pointBank S.theta:=Submodule.smul_mem _ _ (V2_in_selector630 S)
  have he:=mem_cancel_left630 hm hp
  have hγ:=ac_gamma_known630 C 3 8 (by decide)
  have hc:acCoeff630 S 3 8≠0:=by simpa [acCoeff630,hγ,acGammaKnown630] using hα
  exact (Submodule.smul_mem_iff _ hc).mp he

theorem V9_in_selector630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C)
    (hα:T.alpha (selA630 S) 9≠0):T.V 9∈pointBank S.theta:=by
  have hn9:=omitted_ne_assigned630 S 9 (by decide)
  have hm:=ac_remove_omitted630 S 4 {9} (by simp [hn9]) (by
    intro i hi hn
    fin_cases i <;>simp [terminalKnown630,acGammaKnown630] at hi hn ⊢)
  simp at hm
  have hγ:=ac_gamma_known630 C 4 9 (by decide)
  have hc:acCoeff630 S 4 9≠0:=by simpa [acCoeff630,hγ,acGammaKnown630] using hα
  exact (Submodule.smul_mem_iff _ hc).mp hm

theorem omitted_selector_impossible630 {T:Tape730 (K:=K)} {C:ExactTable630 T} (S:OmittedSelector630 C):False:=by
  let G:=activeSlice T.rotate (selA630 S)
  have hbank:∀i∈G,T.V i∈pointBank S.theta:=by
    intro i hi
    have hα:T.alpha (selA630 S) i≠0:=by simpa only [G,activeSlice,Finset.mem_filter,Finset.mem_univ,true_and,MatrixTape.alpha] using hi
    have hm:i∈insert S.h terminalKnown630:=by
      by_contra hn
      exact hα (S.hzero i hn)
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact ac_first630 S
    · have hhh:i=2∨i=5∨i=6∨i=7∨i=8∨i=9:=by simpa [terminalKnown630] using hm
      rcases hhh with rfl|rfl|rfl|rfl|rfl|rfl
      · exact V2_in_selector630 S
      · exact False.elim (hα (alpha56_zero630 S).1)
      · exact False.elim (hα (alpha56_zero630 S).2)
      · exact False.elim (hα (alpha7_zero630 S))
      · exact V8_in_selector630 S hα
      · exact V9_in_selector630 S hα
  have hc:=exact_point_capacity3 C.exact.rotate (by simp) S.theta S.thetaNZ G hbank
  have h3:=rankOne_support_mass C.exact.rotate S.theta vec2 S.thetaNZ frame_vec2_ne730
  rw [Fintype.card_fin] at h3
  change 3≤G.card at h3
  have hAtom:CAtom T.rotate G:=⟨by omega,S.theta,vec2,S.thetaNZ,frame_vec2_ne730,rfl⟩
  have hh:S.h∈G:=by
    change S.h∈Finset.univ.filter (fun i=>T.alpha (Matrix.vecMulVec S.theta vec2) i≠0)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,S.hactive⟩
  rcases C.stations.allA G hAtom with he|he
  · rw [he] at hh
    exact (Finset.mem_sdiff.mp S.hUnknown).2 ((show A0set630⊆assigned627 by decide) hh)
  · rw [he] at hh
    exact (Finset.mem_sdiff.mp S.hUnknown).2 ((show A1set630⊆assigned627 by decide) hh)

theorem exact_chart630_impossible {T:Tape730 (K:=K)} (C:ExactTable630 T):False:=by
  obtain ⟨S⟩:=omitted_selector_exists630 C
  exact omitted_selector_impossible630 S

#print axioms omitted_selector_impossible630
#print axioms exact_chart630_impossible
end M3Low630
