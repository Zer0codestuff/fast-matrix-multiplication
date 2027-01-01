import E627FinalPack03
import PairFiveChart627


/- Exact body of CrossEndpointTerminal627.lean; original imports hoisted. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

namespace CrossGeometry627
variable {T:Tape730 (K:=K)} {P_A:PlaneIncidence627 T.reverse}
    {P_B:PlaneIncidence627 T.rotate.rotate} {D_A:FiveData627 P_A} {D_B:FiveData627 P_B}
    {E_A:SixData627 D_A} {E_B:SixData627 D_B}
    {A_A:OppositeData627R E_A} {A_B:OppositeData627R E_B}
    {N_A:ModeData627 A_A} {N_B:ModeData627 A_B} (C:CrossGeometry627 N_A N_B)

theorem common_unknown (h:T.BrentExact) (W:CrossWitness627 C):W.i=W.j:=by
  classical
  let Q_A:=W.QA
  let Q_B:=W.QB
  have hA1:Q_A.M.l=E_A.l1:=W.hA1
  have hB1:Q_B.M.l=E_B.l1:=W.hB1
  let i:=W.i
  let j:=W.j
  have hi:i∈unknown627:=W.hi
  have hj:j∈unknown627:=W.hj
  have hcutA:Q_A.cut={A_A.X,i}:=W.hcutA
  have hcutB:Q_B.cut={A_B.X,j}:=W.hcutB
  have hWeA:T.W E_A.e∈pointBank Q_A.M.b:=W.hWeA
  have hEA:activeSlice T.rotate.rotate (Matrix.vecMulVec Q_A.M.b Q_A.M.t)=insert i (endpointKnown627 A_A):=by
    rw [←reverse_beta730 T Q_A.M.b Q_A.M.t]
    exact Q_A.endpoint_f_native_known i hA1 hcutA
  have hEB:activeSlice T.rotate (Matrix.vecMulVec Q_B.M.t Q_B.M.b)=insert j (endpointKnown627 A_B):=
    Q_B.endpoint_f_native_known j hB1 hcutB
  have hUn:i=j:=by
    by_contra hn
    have hi0:i∉endpointKnown627 A_B:=fun hm=>(Finset.mem_sdiff.mp hi).2 (C.hEK_B hm)
    have hj0:j∉endpointKnown627 A_A:=fun hm=>(Finset.mem_sdiff.mp hj).2 (C.hEK_A hm)
    have hInter:activeSlice T.rotate (Matrix.vecMulVec Q_B.M.t Q_B.M.b)∩
        activeSlice T.rotate.rotate (Matrix.vecMulVec Q_A.M.b Q_A.M.t)={E_A.e,E_A.l1}:=by
      rw [hEA,hEB,←C.hEndpoint]
      ext k
      by_cases hi':k=i
      · subst k
        simp [hn,hi0]
      · by_cases hj':k=j
        · subst k
          simp [Ne.symm hn,hj0]
        · simp [hi',hj',and_comm]
    have hWO:T.W E_A.l1∈pointBank P_A.b:=by
      have hh:=rankOne_support3_transpose_bank h.reverse.rotate.rotate P_A.t P_A.b P_A.ht P_A.hb (by simp)
        (by rw [P_A.hmiss];exact P_A.hmiss3) E_A.l1 (P_A.hmiss.symm▸E_A.hl1)
      exact hh
    have hnot:T.W E_A.l1∉pointBank Q_A.M.b:=by
      intro hm
      have hz:=Submodule.disjoint_def.mp (pointBank_disjoint_of_distinct _ _ P_A.hb Q_A.M.hb (Ne.symm Q_A.M.hbline)) _ hWO hm
      exact minimal_U_nonzero (exact_minimal21 h.rotate.rotate (by simp)) E_A.l1 hz
    exact two_common_native_label_impossible627 h Q_B.M.t Q_B.M.b Q_A.M.b Q_A.M.t
      E_A.e E_A.l1 C.hEL hInter hWeA hnot
  exact hUn

end CrossGeometry627
#print axioms CrossGeometry627.common_unknown
end M3Low627

/- Exact body of CrossModes627.lean; original imports hoisted. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

namespace CrossGeometry627
variable {T:Tape730 (K:=K)} {P_A:PlaneIncidence627 T.reverse}
    {P_B:PlaneIncidence627 T.rotate.rotate} {D_A:FiveData627 P_A} {D_B:FiveData627 P_B}
    {E_A:SixData627 D_A} {E_B:SixData627 D_B}
    {A_A:OppositeData627R E_A} {A_B:OppositeData627R E_B}
    {N_A:ModeData627 A_A} {N_B:ModeData627 A_B} (C:CrossGeometry627 N_A N_B)

include C in
theorem cross_impossible (h:T.BrentExact) (h7A:P_A.I.card=7) (h7B:P_B.I.card=7)
    (hnA:N_A.param≠0) (hnB:N_B.param≠0):False:=by
  classical
  obtain ⟨W⟩:=C.cross_witness h h7A h7B hnA hnB
  let Q_A:=W.QA
  let Q_B:=W.QB
  have hA1:Q_A.M.l=E_A.l1:=W.hA1
  have hB1:Q_B.M.l=E_B.l1:=W.hB1
  let i:=W.i
  let j:=W.j
  have hi:i∈unknown627:=W.hi
  have hj:j∈unknown627:=W.hj
  have hcutA:Q_A.cut={A_A.X,i}:=W.hcutA
  have hcutB:Q_B.cut={A_B.X,j}:=W.hcutB
  have hUn:i=j:=C.common_unknown h W
  have hSA:activeSlice T (Matrix.vecMulVec Q_A.p D_A.q)=insert i (selectorKnown627 A_A):=by
    rw [←activeSlice_reverse_rotate_outer T Q_A.p D_A.q]
    exact Q_A.selector_f_native_known i h.reverse hA1 hcutA
  have hSB:activeSlice T (Matrix.vecMulVec D_B.q Q_B.p)=insert i (selectorKnown627 A_B):=by
    rw [hUn];exact Q_B.selector_f_native_known j h.rotate.rotate hB1 hcutB
  have hS5: (activeSlice T (Matrix.vecMulVec Q_A.p D_A.q)).card=5:=by
    rw [←activeSlice_reverse_rotate_outer T Q_A.p D_A.q]
    exact (Q_A.covered_support h.reverse (Or.inl hA1)).2
  have hS5':(activeSlice T (Matrix.vecMulVec D_B.q Q_B.p)).card=5:=(Q_B.covered_support h.rotate.rotate (Or.inl hB1)).2
  have h6:(activeSlice T (Matrix.vecMulVec Q_A.p D_A.q)∪activeSlice T (Matrix.vecMulVec D_B.q Q_B.p)).card≤6:=by
    rw [hSA,hSB]
    have he:insert i (selectorKnown627 A_A)∪insert i (selectorKnown627 A_B)=insert i (selectorKnown627 A_A∪selectorKnown627 A_B):=by
      ext k;simp <;> tauto
    rw [he]
    have h5:=C.hSelU
    by_cases hm:i∈selectorKnown627 A_A∪selectorKnown627 A_B
    · rw [Finset.insert_eq_of_mem hm]
      omega
    · rw [Finset.card_insert_of_notMem hm]
      omega
  have hne:activeSlice T (Matrix.vecMulVec Q_A.p D_A.q)≠activeSlice T (Matrix.vecMulVec D_B.q Q_B.p):=by
    intro he
    rw [hSA,hSB] at he
    have hx:P_A.X∈insert i (selectorKnown627 A_A):=by simp [selectorKnown627]
    rw [he] at hx
    rcases Finset.mem_insert.mp hx with he'|hm
    · exact (Finset.mem_sdiff.mp hi).2 (he'▸C.hSelX)
    · exact C.hSelXnot hm
  have hqA:D_A.q≠0:=fun hz=>D_A.hq (congrFun hz D_A.j0)
  have hqB:D_B.q≠0:=fun hz=>D_B.hq (congrFun hz D_B.j0)
  exact two_distinct_five_union_six627 h Q_A.p D_B.q D_A.q Q_B.p Q_A.hp hqB hqA Q_B.hp hne hS5 hS5' h6

end CrossGeometry627
#print axioms CrossGeometry627.cross_impossible
end M3Low627

/- Exact body of Low223Residual627.lean; original imports hoisted. -/
/-! Explicit cross-paired charts and final physical 627 contradiction. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3Graph
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

noncomputable def crossA0B1_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    CrossGeometry627 (modeA0_data627 C) (modeB1_data627 C):=by
  classical
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (12:Fin 21)∈C2set627;decide
  · change (11:Fin 21)∈C1set627;decide
  · change (10:Fin 21)∉C1set627;decide
  · change (10:Fin 21)∉C2set627;decide
  · change dotProduct (vec1:Vec3 K) (vec0:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
  · change dotProduct (vec2:Vec3 K) (p1_627:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
  · change Matrix.vecMul (vec1:Vec3 K) (T.W 7)=0
    rw [C.W 7 (by decide)]
    funext k;fin_cases k <;> simp [Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply,Wtable627,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
  · change Matrix.vecMul (vec2:Vec3 K) (T.W 8).transpose=0
    rw [C.W 8 (by decide)]
    funext k;fin_cases k <;> simp [Matrix.vecMul,dotProduct,Matrix.transpose_apply,Matrix.vecMulVec_apply,Wtable627,Fin.sum_univ_three,vec0,vec1,vec2]
  · change (7:Fin 21)∉I5A0627;decide
  · change (8:Fin 21)∉I5B1627;decide
  · change (0:Fin 21)≠7;decide
  · change (0:Fin 21)≠8;decide
  · change (10:Fin 21)≠1;decide
  · change ({1,7,10,12}:Finset (Fin 21))∩{1,8,10,11}={10,1};decide
  · change ({1,7,10,12}:Finset (Fin 21))⊆assigned627;decide
  · change ({1,8,10,11}:Finset (Fin 21))⊆assigned627;decide
  · change (({6,1,7,8}:Finset (Fin 21))∪{9,1,8,7}).card≤5;decide
  · change (6:Fin 21)∈assigned627;decide
  · change (6:Fin 21)∉({9,1,8,7}:Finset (Fin 21));decide

theorem crossA0B1_impossible627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (ha:(planeA0_data627 C).I.card=7) (hb:(planeB1_data627 C).I.card=7):False:=by
  obtain ⟨QA⟩:=SevenBase627.exists_of_plane (sixA0_data627 C) C.exact.reverse ha
  obtain ⟨QB⟩:=SevenBase627.exists_of_plane (sixB1_data627 C) C.exact.rotate.rotate hb
  have hA:=((pairA_data627 C).seven_params_nonzero C.exact.reverse QA ha).1
  have hB:=((pairB_data627 C).swap.seven_params_nonzero C.exact.rotate.rotate QB hb).1
  exact (crossA0B1_data627 C).cross_impossible C.exact ha hb hA hB

#print axioms crossA0B1_data627
#print axioms crossA0B1_impossible627

noncomputable def crossA1B0_data627 {T:Tape730 (K:=K)} (C:ExactTable627 T):
    CrossGeometry627 (modeA1_data627 C) (modeB0_data627 C):=by
  classical
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (11:Fin 21)∈C1set627;decide
  · change (12:Fin 21)∈C2set627;decide
  · change (10:Fin 21)∉C2set627;decide
  · change (10:Fin 21)∉C1set627;decide
  · change dotProduct (vec0:Vec3 K) (vec1:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
  · change dotProduct (vec1:Vec3 K) (p0_627:Vec3 K)=0
    simp [dotProduct,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
  · change Matrix.vecMul (vec0:Vec3 K) (T.W 6)=0
    rw [C.W 6 (by decide)]
    funext k;fin_cases k <;> simp [Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply,Wtable627,Fin.sum_univ_three,vec0,vec1,vec2,p0_627,p1_627]
  · change Matrix.vecMul (vec1:Vec3 K) (T.W 9).transpose=0
    rw [C.W 9 (by decide)]
    funext k;fin_cases k <;> simp [Matrix.vecMul,dotProduct,Matrix.transpose_apply,Matrix.vecMulVec_apply,Wtable627,Fin.sum_univ_three,vec0,vec1,vec2]
  · change (6:Fin 21)∉I5A1627;decide
  · change (9:Fin 21)∉I5B0627;decide
  · change (1:Fin 21)≠6;decide
  · change (1:Fin 21)≠9;decide
  · change (10:Fin 21)≠0;decide
  · change ({0,6,10,11}:Finset (Fin 21))∩{0,9,10,12}={10,0};decide
  · change ({0,6,10,11}:Finset (Fin 21))⊆assigned627;decide
  · change ({0,9,10,12}:Finset (Fin 21))⊆assigned627;decide
  · change (({7,0,6,9}:Finset (Fin 21))∪{8,0,9,6}).card≤5;decide
  · change (7:Fin 21)∈assigned627;decide
  · change (7:Fin 21)∉({8,0,9,6}:Finset (Fin 21));decide

theorem crossA1B0_impossible627 {T:Tape730 (K:=K)} (C:ExactTable627 T)
    (ha:(planeA1_data627 C).I.card=7) (hb:(planeB0_data627 C).I.card=7):False:=by
  obtain ⟨QA⟩:=SevenBase627.exists_of_plane (sixA1_data627 C) C.exact.reverse ha
  obtain ⟨QB⟩:=SevenBase627.exists_of_plane (sixB0_data627 C) C.exact.rotate.rotate hb
  have hA:=((pairA_data627 C).swap.seven_params_nonzero C.exact.reverse QA ha).1
  have hB:=((pairB_data627 C).seven_params_nonzero C.exact.rotate.rotate QB hb).1
  exact (crossA1B0_data627 C).cross_impossible C.exact ha hb hA hB

#print axioms crossA1B0_data627
#print axioms crossA1B0_impossible627


theorem exact_chart627_impossible {T:Tape730 (K:=K)} (C:ExactTable627 T):False:=by
  obtain hA0|hA0:=(sixA0_data627 C).plane_five_or_seven C.exact.reverse
  · have hB0:(planeB0_data627 C).I.card=7:=by
      rcases (sixB0_data627 C).plane_five_or_seven C.exact.rotate.rotate with h|h
      · exact False.elim (pair0_five_impossible627 C hA0 h)
      · exact h
    have hB1:(planeB1_data627 C).I.card=5:=by
      rcases (sixB1_data627 C).plane_five_or_seven C.exact.rotate.rotate with h|h
      · exact h
      · exact False.elim (sameB_seven_impossible627 C hB0 h)
    rcases (sixA1_data627 C).plane_five_or_seven C.exact.reverse with h|h
    · exact pair1_five_impossible627 C h hB1
    · exact crossA1B0_impossible627 C h hB0
  · rcases (sixB1_data627 C).plane_five_or_seven C.exact.rotate.rotate with h|h
    · rcases (sixA1_data627 C).plane_five_or_seven C.exact.reverse with h'|h'
      · exact pair1_five_impossible627 C h' h
      · exact sameA_seven_impossible627 C hA0 h'
    · exact crossA0B1_impossible627 C hA0 h

theorem raw627_impossible (R:Raw627 K):False:=by
  obtain ⟨T,⟨C⟩⟩:=exact_chart627_exists R
  exact exact_chart627_impossible C

theorem physical627_impossible {I:Type*} [Fintype I] [DecidableEq I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns223) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hg:N.family.graph=⟨6,29,27⟩):False:=by
  obtain ⟨R⟩:=raw627OfNumbering N h hI hg
  exact raw627_impossible R

#print axioms exact_chart627_impossible
#print axioms raw627_impossible
#print axioms physical627_impossible
end M3Low627
