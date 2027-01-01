import OddDirectedProductBound

/-! Exact four-dimensional native test space for an old-empty
central profile. Its literal annihilator contains a full physical
rowbank, so the old-empty class has at most four labels. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldEmpty666 (T:Tape):Finset (Fin 21):=
  oddUnknown666.filter (fun i=>oddBetaRow666 T i 0=0∧oddBetaRow666 T i 1=0)

def oldNonempty666 (T:Tape):Finset (Fin 21):=oddUnknown666\oldEmpty666 T

def oldA_nonB666 :Finset (Fin 21):=oddAunion\oddBunion

def oldEmptyTestBasis666:Fin 4→M:=
  ![Matrix.vecMulVec (basisE 0) (basisE 1),
    Matrix.vecMulVec (basisE 1) (basisE 0),
    Matrix.vecMulVec (basisE 0) (basisE 2),
    Matrix.vecMulVec (basisE 1) (basisE 2)]

def oldEmptyTests666:Submodule K M:=Submodule.span K (Set.range (oldEmptyTestBasis666 (K:=K)))

theorem oldEmptyTestBasis_independent666:LinearIndependent K (oldEmptyTestBasis666 (K:=K)):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  rw [Fin.sum_univ_four] at hc
  have h0:=congrArg (fun A:M=>A 0 1) hc
  have h1:=congrArg (fun A:M=>A 1 0) hc
  have h2:=congrArg (fun A:M=>A 0 2) hc
  have h3:=congrArg (fun A:M=>A 1 2) hc
  fin_cases j
  · simpa [oldEmptyTestBasis666,Matrix.vecMulVec_apply,basisE] using h0
  · simpa [oldEmptyTestBasis666,Matrix.vecMulVec_apply,basisE] using h1
  · simpa [oldEmptyTestBasis666,Matrix.vecMulVec_apply,basisE] using h2
  · simpa [oldEmptyTestBasis666,Matrix.vecMulVec_apply,basisE] using h3

theorem oldEmptyTests_rank666:Module.finrank K (oldEmptyTests666 (K:=K))=4:=by
  rw [oldEmptyTests666,finrank_span_eq_card oldEmptyTestBasis_independent666,Fintype.card_fin]

theorem oldEmptyTests_plane666 (B:M) (hB:B∈oldEmptyTests666 (K:=K)):leftApply (basisE 2) B=0:=by
  have hsub:oldEmptyTests666 (K:=K)≤(leftApply (Q:=Fin 3) (basisE 2)).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    fin_cases j <;> ext p <;> simp [oldEmptyTestBasis666,leftApply_eq_vecMul,Matrix.vecMul,Matrix.vecMulVec_apply,dotProduct,basisE,Fin.sum_univ_three]
  exact LinearMap.mem_ker.mp (hsub hB)

theorem oldEmptyTests_row_two_zero666 (B:M) (hB:B∈oldEmptyTests666 (K:=K)) (j:Fin 3):B 2 j=0:=by
  have hh:=congrFun (oldEmptyTests_plane666 B hB) j
  simpa [leftApply_eq_vecMul,Matrix.vecMul,dotProduct,basisE,Fin.sum_univ_three] using hh

theorem oldEmptyTests_full_row666:
    Module.finrank K (colAggregate ((oldEmptyTests666 (K:=K)).map
      (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap))=3:=by
  classical
  let E:=(oldEmptyTests666 (K:=K)).map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap
  have hmem(j:Fin 3):(basisE j:V)∈colAggregate E:=by
    let l:Fin 4:=if j=0 then 1 else if j=1 then 0 else 2
    let p:Fin 3:=if j=0 then 1 else 0
    have hB:(oldEmptyTestBasis666 l:M).transpose∈E:=⟨oldEmptyTestBasis666 l,Submodule.subset_span ⟨l,rfl⟩,rfl⟩
    have he:(fun q=>((oldEmptyTestBasis666 l:M).transpose) q p)=basisE j:=by
      funext q;fin_cases j <;> fin_cases q <;> simp [l,p,oldEmptyTestBasis666,basisE,Matrix.vecMulVec_apply]
    exact Submodule.subset_span ⟨_,hB,p,he.symm⟩
  have htop:colAggregate E=⊤:=by
    apply top_le_iff.mp
    rw [←(Pi.basisFun K (Fin 3)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have he : (Pi.basisFun K (Fin 3)) j = (basisE j:V):=by
      funext x
      simp [basisE,Pi.single_apply]
    rw [he]
    exact hmem j
  rw [show colAggregate E=⊤ from htop,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

theorem trace_flip666 (B X:M):traceLinearMap B X=traceLinearMap X B:=by
  change (∑s:Fin 3,∑q:Fin 3,B s q*X q s)=∑s:Fin 3,∑q:Fin 3,X s q*B q s
  rw [Finset.sum_comm]
  simp [mul_comm]

theorem oldEmptyTests_beta_zero666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (i:Fin 21) (hi:i∈oldEmpty666 R.T∪oldA_nonB666) (B:M) (hB:B∈oldEmptyTests666 (K:=K)):
    R.T.beta B i=0:=by
  classical
  have hNotB:i∉oddBunion:=by
    rcases Finset.mem_union.mp hi with he|ha
    · have hN: i∈oddUnknown666:=(Finset.mem_filter.mp he).1
      have hd:Disjoint oddUnknown666 oddBunion:=by decide
      exact fun h=>Finset.disjoint_left.mp hd hN h
    · exact (Finset.mem_sdiff.mp ha).2
  have hbeta(j:Fin 2):oddBetaRow666 R.T i (oldAxis j)=0:=by
    rcases Finset.mem_union.mp hi with he|ha
    · have hz:oddBetaRow666 R.T i 0=0∧oddBetaRow666 R.T i 1=0:=(Finset.mem_filter.mp he).2
      fin_cases j
      · exact hz.1
      · exact hz.2
    · rw [oddBetaRow666,(D.Vrow i).mpr (Finset.mem_sdiff.mp ha).1]
      rfl
  have hold(j:Fin 2):R.T.beta (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))) i=0:=by
    have hh:i∉activeSlice R.T.rotate.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))) :=by
      rw [R.Beq]
      intro h
      apply hNotB
      fin_cases j
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    change R.T.rotate.rotate.gamma (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))) i=0
    simpa [activeSlice] using hh
  -- Use an actual single-coordinate linear form, not a goal-specific
  -- evaluator or an assumed support relation.
  let f:M→ₗ[K]K:=(LinearMap.proj i).comp R.T.betaLin
  have hf:oldEmptyTests666 (K:=K)≤f.ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change R.T.beta (oldEmptyTestBasis666 j) i=0
    fin_cases j
    · exact hold 0
    · exact hold 1
    · exact (beta_old_test666 R.T i 0).trans (hbeta 0)
    · exact (beta_old_test666 R.T i 1).trans (hbeta 1)
  exact LinearMap.mem_ker.mp (hf hB)

theorem oldEmpty_literal_cap666 (R:NormalOdd666 K) (D:OddSixAxes666 R):(oldEmpty666 R.T).card≤4:=by
  classical
  let E:=oldEmptyTests666 (K:=K)
  let N:=normalTests E
  have hd:=normalTests_finrank E
  rw [oldEmptyTests_rank666,Fintype.card_fin] at hd
  have hN:Module.finrank K N=5:=by change Module.finrank K N+4=9 at hd;omega
  have hrow:rowOnlyBank (K∙(basisE (2:Fin 3):V))≤N:=by
    intro V' hV
    apply (mem_normalTests E V').mpr
    intro B hB
    change (∑s:Fin 3,∑q:Fin 3,V' s q*B q s)=0
    apply Finset.sum_eq_zero
    intro s _
    have hcol(q:Fin 3) (hq:q≠2):V' s q=0:=by
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hV s)
      have hh:=congrFun hc q
      simpa [basisE,hq] using hh.symm
    rw [Fin.sum_univ_three,hcol 0 (by decide),hcol 1 (by decide),oldEmptyTests_row_two_zero666 B hB s]
    simp
  let G:=oldEmpty666 R.T∪oldA_nonB666
  have hG:∀i∈G,R.T.V i∈N:=by
    intro i hi
    apply (mem_normalTests E (R.T.V i)).mpr
    intro B hB
    rw [trace_flip666]
    exact oldEmptyTests_beta_zero666 R D i hi B hB
  have hcap:=exact_fullrow_five_capacity R.exact (by simp) (basisE 2) (oddBasisNZ _) N hrow hN.le G hG
  have hdis:Disjoint (oldEmpty666 R.T) oldA_nonB666:=
    Finset.disjoint_left.mpr (fun i hi hj=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oldA_nonB666) (Finset.mem_filter.mp hi).1 hj)
  have hc:oldA_nonB666.card=4:=by decide
  change G.card≤8 at hcap
  rw [Finset.card_union_of_disjoint hdis,hc] at hcap
  omega

#print axioms oldEmptyTests_rank666
#print axioms oldEmptyTests_plane666
#print axioms oldEmptyTests_full_row666
#print axioms oldEmptyTests_beta_zero666
#print axioms oldEmpty_literal_cap666
end M3Odd222
