import OddOldWordSupport

/-! Literal directed central row code on the nine unknown labels.
The two original coordinate words multiply the next central-row
code into two exact independent C-solo physical U lines. This gives
the at-most-four-dimensional product and exactly two U relations. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)
abbrev OddN:Type := {i:Fin 21 // i∈oddUnknown666}

def unknownUMap666 (T:Tape):(OddN→K)→ₗ[K]M:=bankMap (fun i:OddN=>T.U i)
def unknownGamma666 (T:Tape):V→ₗ[K](OddN→K):=LinearMap.pi (fun i:OddN=>dotLin (wRow T (basisE 2) i))
def unknownBeta666 (T:Tape) (j:Fin 2):OddN→K:=fun i=>oddBetaRow666 T i (oldAxis j)
def directedProduct666 (T:Tape) (j:Fin 2):Submodule K (OddN→K):=
  (unknownGamma666 T).range.map (M3CriticalFive.diagMul (unknownBeta666 T j))

theorem unknown_U_relrank666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    Module.finrank K (unknownUMap666 R.T).ker=2:=by
  have he:=LinearMap.finrank_range_add_finrank_ker (unknownUMap666 R.T)
  have hr:(unknownUMap666 R.T).range=activeU R.T oddUnknown666:=by rw [unknownUMap666,bankMap_range];rfl
  rw [hr,
    unknown_U_rank666 R D,Module.finrank_fintype_fun_eq_card,Fintype.card_coe,oddUnknown_card666] at he
  omega

theorem known_directed_support666 (i:Fin 21):
    i∈oddUnknown666∨i∈oddAunion∨i∈oddBunion∨i=oddCsolo666 0∨i=oddCsolo666 1:=by fin_cases i <;> decide

theorem old_Csolo_beta_nonzero666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    oddBetaRow666 R.T (oddCsolo666 (flipOld666 j)) (oldAxis j)≠0:=by
  let k:=flipOld666 j
  let i:=oddCsolo666 k
  have hi:i∈oddSetsC k:=by fin_cases j <;> decide
  obtain ⟨v,hv⟩:=atom_held_right_dyad R.exact (basisE (oldAxis k)) (basisE (oppositeAxis k))
    (oddBasisNZ _) (oddBasisNZ _) (R.C3 k) i (by change i∈activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis k)) (basisE (oppositeAxis k))); rw [R.Ceq]; exact hi)
  change R.T.V i=Matrix.vecMulVec v (basisE (oppositeAxis k)) at hv
  intro hz
  have hnot:i∉oddAunion:=by fin_cases j <;> decide
  have hβ:oddBetaRow666 R.T i≠0:=fun he=>hnot ((D.Vrow i).mp he)
  apply hβ
  have hh:oddBetaRow666 R.T i=dotProduct (basisE 2) v•basisE (oppositeAxis k):=wRow_outer _ _ _ _ _ hv
  rw [hh]
  have hdot:dotProduct (basisE (2:Fin 3)) v=0:=by
    change oddBetaRow666 R.T i (oldAxis j)=0 at hz
    rw [hh,opp_flip666] at hz
    simpa [basisE] using hz
  rw [hdot,zero_smul]

set_option maxHeartbeats 900000 in
theorem directed_native_sum666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2) (a:V):
    unknownUMap666 R.T ((unknownBeta666 R.T j)*(unknownGamma666 R.T a))=
    -(oddBetaRow666 R.T (oddCsolo666 (flipOld666 j)) (oldAxis j)*
      dotProduct (wRow R.T (basisE 2) (oddCsolo666 (flipOld666 j))) a) • R.T.U (oddCsolo666 (flipOld666 j)):=by
  classical
  let T:=R.T
  let B:M:=Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)
  let C:=Matrix.vecMulVec a (basisE 2)
  let β:=fun i=>oddBetaRow666 T i (oldAxis j)
  let γ:=fun i=>dotProduct (wRow T (basisE 2) i) a
  let z:=fun i=> (β i*γ i)•T.U i
  have hCB:C*B=0:=by
    ext p q
    fin_cases j <;> simp [B,C,Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three,oldAxis,basisE]
  have he:=R.exact.rotate.mul_eq B C
  change (∑i:Fin 21,(T.beta B i*T.gamma C i)•T.U i)=C*B at he
  rw [hCB] at he
  simp_rw [show ∀i,T.beta B i=β i from fun i=>beta_old_test666 T i j,
    show ∀i,T.gamma C i=γ i from fun i=>gamma_outer_wRow T a (basisE 2) i] at he
  change (∑i:Fin 21,z i)=0 at he
  let E:Finset (Fin 21):={oddCsolo666 0,oddCsolo666 1}
  have hsub:oddUnknown666∪E⊆(Finset.univ:Finset (Fin 21)):=Finset.subset_univ _
  have hz:∀i∈(Finset.univ:Finset (Fin 21)),i∉oddUnknown666∪E→z i=0:=by
    intro i _ hi
    rcases known_directed_support666 i with hN|hA|hB|h0|h1
    · exact False.elim (hi (Finset.mem_union_left _ hN))
    · have hβ:β i=0:=by change oddBetaRow666 T i _=0;rw [oddBetaRow666,(D.Vrow i).mpr hA];rfl
      simp [z,hβ]
    · have hγ:γ i=0:=by change dotProduct (wRow T (basisE 2) i) a=0;rw [(D.Wrow i).mpr hB,zero_dotProduct]
      simp [z,hγ]
    · exact False.elim (hi (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl h0))))
    · exact False.elim (hi (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1)))))
  have hdis:Disjoint oddUnknown666 E:=by decide
  rw [←Finset.sum_subset hsub hz,Finset.sum_union hdis] at he
  have hz0:z (oddCsolo666 j)=0:=by
    have hc:oddCsolo666 j∈oddSetsC j:=by fin_cases j <;> decide
    have hb:β (oddCsolo666 j)=0:=oldC_beta_zero666 R j j _ hc rfl
    simp [z,hb]
  have hE:∑i∈E,z i=z (oddCsolo666 (flipOld666 j)):=by
    fin_cases j <;> simp [E,oddCsolo666,flipOld666] <;> exact hz0
  rw [hE] at he
  have hn:(∑i∈oddUnknown666,z i)=-z (oddCsolo666 (flipOld666 j)):=eq_neg_of_add_eq_zero_left he
  have hf:unknownUMap666 T ((unknownBeta666 T j)*(unknownGamma666 T a))=∑i∈oddUnknown666,z i:=by
    change (∑i:OddN,(β i*γ i)•T.U i)=_
    exact (Finset.sum_subtype oddUnknown666 (fun _=>Iff.rfl) z).symm
  rw [hf,hn]
  simp [z,β,γ,neg_smul,T]

#print axioms unknown_U_relrank666
#print axioms old_Csolo_beta_nonzero666
#print axioms directed_native_sum666
end M3Odd222
