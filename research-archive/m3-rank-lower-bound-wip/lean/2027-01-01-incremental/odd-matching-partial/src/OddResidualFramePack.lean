import OddOldEmptyBasePack
import OddColoopBasePack
import AtomReciprocity
import OddOldEmptyCodePack

/-! Exact source body: OddOldResidualBank.lean -/

/-! When the residual W-bank is independent, its native correction
description identifies the literal U span exactly. This uses actual
dual selectors for the old B and residual W banks, not bounds on the
ranks of arbitrary projected native tensors. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldResidualActive666 (T:Tape) (j:Fin 2):Finset (Fin 21):=
  (oldResidual666 T).filter (fun i=>T.beta (newBtest666 j) i≠0)

def oldResidualCorrectionBank666 (T:Tape) (j:Fin 2):Submodule K M:=
  Submodule.span K (Set.range fun i:{i // i∈oddBunion}=>Bcorrection666 T j i.val)

theorem old_residual_card666 (T:Tape):
    (oldResidual666 T).card+(oldEmpty666 T).card=11:=by
  classical
  have he:Disjoint (oldNonempty666 T) {oddCsolo666 0,oddCsolo666 1}:=Finset.disjoint_left.mpr (by
    intro i hi hj
    exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 ({oddCsolo666 0,oddCsolo666 1}:Finset (Fin 21)))
      (Finset.mem_sdiff.mp hi).1 hj)
  have hc:({oddCsolo666 0,oddCsolo666 1}:Finset (Fin 21)).card=2:=by decide
  rw [oldResidual666,Finset.card_union_of_disjoint he,hc]
  have h:=old_nonempty_card666 T
  omega

theorem old_residual_W_independent666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (hEq:(oldResidual666 R.T).card≤6+Module.finrank K (oldGammaSpan666 R.T)):
    LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val):=by
  apply linearIndependent_iff_card_le_finrank_span.mpr
  rw [Fintype.card_coe]
  change (oldResidual666 R.T).card≤Module.finrank K (activeU R.T.rotate.rotate (oldResidual666 R.T))
  exact hEq.trans (old_residual_W_rank666 R D)

set_option maxHeartbeats 800000 in
theorem old_residual_U_exact666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2)
    (hLI:LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val)):
    activeU R.T (oldResidualActive666 R.T j)=oldResidualCorrectionBank666 R.T j:=by
  classical
  let T:=R.T
  let J:=oldResidual666 T
  let H:=oldResidualActive666 T j
  let S:=oldResidualCorrectionBank666 T j
  let β:=fun i=>T.beta (newBtest666 j) i
  have hright(C:M):∑i∈oddBunion,T.gamma C i•Bcorrection666 T j i∈S:=
    Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  have hleft(C:M):∑i∈J,(β i*T.gamma C i)•T.U i∈activeU T H:=by
    apply Submodule.sum_mem
    intro i hi
    by_cases hz:β i=0
    · rw [hz,zero_mul,zero_smul];exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (activeU_mem T H i (Finset.mem_filter.mpr ⟨hi,hz⟩))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi:i.val∈J:=(Finset.mem_filter.mp i.property).1
    have hβ:β i.val≠0:=(Finset.mem_filter.mp i.property).2
    obtain ⟨C,hC,hCrest⟩:=independent_literal_alpha_selector666 T.rotate.rotate J hLI i.val hi
    have hγ:T.gamma C i.val=1:=hC
    have hz(k:Fin 21) (hk:k∈J) (hne:k≠i.val):T.gamma C k=0:=hCrest k hk hne
    have he:=old_residual_correction_sum666 R D j C
    change (∑k∈J,(β k*T.gamma C k)•T.U k)=_ at he
    rw [Finset.sum_eq_single i.val (by intro k hk hne;rw [hz k hk hne,mul_zero,zero_smul])
      (fun hh=>False.elim (hh hi)),hγ,mul_one] at he
    exact (Submodule.smul_mem_iff _ hβ).mp (he.symm ▸ hright C)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨C,hC,hCrest⟩:=independent_literal_alpha_selector666 T.rotate.rotate oddBunion (oldB_W_independent666 R D) i.val i.property
    have hγ:T.gamma C i.val=1:=hC
    have hz(k:Fin 21) (hk:k∈oddBunion) (hne:k≠i.val):T.gamma C k=0:=hCrest k hk hne
    have he:=old_residual_correction_sum666 R D j C
    rw [Finset.sum_eq_single i.val (by intro k hk hne;rw [hz k hk hne,zero_smul])
      (fun hh=>False.elim (hh i.property)),hγ,one_smul] at he
    change Bcorrection666 T j i.val∈activeU T H
    rw [←he]
    exact hleft C

#print axioms old_residual_W_independent666
#print axioms old_residual_U_exact666
end M3Odd222


/-! Exact source body: OddOldBFrame.lean -/

/-! Literal reciprocal frame of each old B station in the odd chart.
The column vectors are normalized by the actual nonzero old beta
coefficient, while the literal U and W matrices remain unchanged. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddBindex666 (j:Fin 2) (k:Fin 3):Fin 21:=if j=0 then ![2,4,8] k else ![0,5,9] k

theorem oddBindex_mem666 (j:Fin 2) (k:Fin 3):oddBindex666 j k∈oddSetsB j:=by fin_cases j <;> fin_cases k <;> decide
theorem oddBindex_inj666 (j:Fin 2):Function.Injective (oddBindex666 j):=by fin_cases j <;> decide
theorem oddBindex_cover666 (j:Fin 2) (i:Fin 21) (hi:i∈oddSetsB j):∃k,oddBindex666 j k=i:=by
  have he:Finset.univ.image (oddBindex666 j)=oddSetsB j:=by fin_cases j <;> decide
  obtain ⟨k,_,hk⟩:=Finset.mem_image.mp (he.symm ▸ hi)
  exact ⟨k,hk⟩

def oddBindexSubtype666 (j:Fin 2) (k:Fin 3):{i // i∈oddSetsB j}:=⟨oddBindex666 j k,oddBindex_mem666 j k⟩

structure OddBFrame666 (R:NormalOdd666 K) (j:Fin 2) where
  col : Fin 3→V
  row : Fin 3→V
  coeff : Fin 3→K
  coeffEq : ∀k,coeff k=R.T.beta (oldBtest666 j) (oddBindex666 j k)
  coeffNZ : ∀k,coeff k≠0
  Ueq : ∀k,R.T.U (oddBindex666 j k)=Matrix.vecMulVec (col k) (basisE (oppositeAxis j))
  Weq : ∀k,R.T.W (oddBindex666 j k)=Matrix.vecMulVec (basisE (oldAxis j)) (row k)
  dual : ∀k l,coeff k*dotProduct (col k) (row l)=if k=l then 1 else 0

set_option maxHeartbeats 600000 in
theorem odd_B_frame666 (R:NormalOdd666 K) (j:Fin 2):Nonempty (OddBFrame666 R j):=by
  classical
  let T:=R.T.rotate.rotate
  let a:V:=basisE (oldAxis j)
  let r:V:=basisE (oppositeAxis j)
  have he:activeSlice T (Matrix.vecMulVec a r)=oddSetsB j:=R.Beq j
  obtain ⟨b,d,hd,hdual⟩:=rankOne_support3_reciprocal R.exact.rotate.rotate a r
    (oddBasisNZ _) (oddBasisNZ _) (by simp) (R.B3 j)
  let e:Fin 3→{i // i∈activeSlice T (Matrix.vecMulVec a r)}:=fun k=>⟨oddBindex666 j k,he.symm ▸ oddBindex_mem666 j k⟩
  let c:Fin 3→K:=fun k=>T.gamma (Matrix.vecMulVec a r) (e k)
  have hinj:Function.Injective e:=fun k l h=>oddBindex_inj666 j (congrArg (fun x:{i // i∈activeSlice T (Matrix.vecMulVec a r)}=>x.val) h)
  refine ⟨⟨fun k=>d (e k),fun k=>b (e k),c,fun k=>rfl,?_,?_,?_,?_⟩⟩
  · intro k
    change T.gamma (Matrix.vecMulVec a r) (e k)≠0
    simpa [activeSlice] using (e k).property
  · intro k
    exact (hd (e k)).2
  · intro k
    exact (hd (e k)).1
  · intro k l
    have hh:=hdual (e k) (e l)
    change c k*dotProduct (d (e k)) (b (e l))=if e k=e l then 1 else 0 at hh
    by_cases h:k=l
    · simp [h] at hh ⊢
      exact hh
    · have hne:e k≠e l:=fun he=>h (hinj he)
      simpa [h,hne] using hh

namespace OddBFrame666
variable {R:NormalOdd666 K} {j:Fin 2} (F:OddBFrame666 R j)

def normalizedCol (k:Fin 3):V:=F.coeff k•F.col k

theorem col_reciprocal (k l:Fin 3):dotProduct (F.normalizedCol k) (F.row l)=if k=l then 1 else 0:=by
  rw [normalizedCol,smul_dotProduct,smul_eq_mul,F.dual]

theorem normalizedCols_independent:LinearIndependent K F.normalizedCol:=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc l
  have he:=congrArg (dotLin (F.row l)) hc
  rw [map_sum] at he
  simp only [map_smul,map_zero] at he
  have hterm(k:Fin 3):dotLin (F.row l) (F.normalizedCol k)=if k=l then 1 else 0:=by
    change dotProduct (F.row l) (F.normalizedCol k)=_
    rw [dotProduct_comm,F.col_reciprocal]
  simpa [hterm,smul_eq_mul,mul_ite] using he

theorem colNZ (k:Fin 3):F.col k≠0:=by
  intro h
  have he:=F.dual k k
  simp [h] at he

theorem rowNZ (k:Fin 3):F.row k≠0:=by
  intro h
  have he:=F.dual k k
  simp [h] at he

theorem U_central_column (k:Fin 3):(R.T.U (oddBindex666 j k)).mulVec (basisE (oppositeAxis j))=F.col k:=by
  rw [F.Ueq,Matrix.vecMulVec_mulVec]
  have h:dotProduct (basisE (oppositeAxis j):V) (basisE (oppositeAxis j))=1:=by fin_cases j <;> simp [basisE,dotProduct]
  rw [h,op_smul_eq_smul,one_smul]

theorem correction_eq (k:Fin 3):
    Bcorrection666 R.T j (oddBindex666 j k)=
      Matrix.vecMulVec (F.normalizedCol k)
        (basisE 2-(R.T.beta (newBtest666 j) (oddBindex666 j k)/F.coeff k)•basisE (oppositeAxis j)):=by
  rw [Bcorrection666,F.U_central_column,←F.coeffEq,F.Ueq]
  ext p q
  simp only [normalizedCol,Matrix.vecMulVec_apply,Matrix.sub_apply,Matrix.smul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [F.coeffNZ k] <;> ring

end OddBFrame666

#print axioms odd_B_frame666
#print axioms OddBFrame666.normalizedCols_independent
#print axioms OddBFrame666.correction_eq
end M3Odd222


/-! Exact source body: OddOldBFrameGeometry.lean -/

/-! Exact old B frame geometry in the physical odd matching. The AB,
BC and solo columns have the literal reciprocal independence and
the exact central/old coordinate constraints forced by their known
atom incidence. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

namespace OddBFrame666
variable {R:NormalOdd666 K} {j:Fin 2} (F:OddBFrame666 R j)

def ratio (k:Fin 3):K:=R.T.beta (newBtest666 j) (oddBindex666 j k)/F.coeff k

theorem ratio_AB_zero (D:OddSixAxes666 R):F.ratio 0=0:=by
  have ha:oddBindex666 j 0∈oddAunion:=by fin_cases j <;> decide
  rw [ratio,newBtest666,beta_old_test666,oddBetaRow666,(D.Vrow _).mpr ha]
  simp

theorem ratio_BC_nonzero (D:OddSixAxes666 R):F.ratio 1≠0:=by
  let i:=oddBindex666 j 1
  have hi:i∈oddSetsC (flipOld666 j):=by fin_cases j <;> decide
  obtain ⟨v,hv⟩:=atom_held_right_dyad R.exact (basisE (oldAxis (flipOld666 j))) (basisE (oppositeAxis (flipOld666 j)))
    (oddBasisNZ _) (oddBasisNZ _) (R.C3 (flipOld666 j)) i (by
      change i∈activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis (flipOld666 j))) (basisE (oppositeAxis (flipOld666 j))))
      rwa [R.Ceq])
  change R.T.V i=Matrix.vecMulVec v (basisE (oppositeAxis (flipOld666 j))) at hv
  have hVR:oddBetaRow666 R.T i=dotProduct (basisE 2) v•basisE (oldAxis j):=by
    change Matrix.vecMul (basisE 2) (R.T.V i)=_
    rw [hv,Matrix.vecMul_vecMulVec,opp_flip666]
  have hv0:dotProduct (basisE 2) v≠0:=by
    intro he
    have hz:oddBetaRow666 R.T i=0:=by rw [hVR,he,zero_smul]
    exact (by fin_cases j <;> decide : i∉oddAunion) ((D.Vrow i).mp hz)
  rw [ratio,newBtest666,beta_old_test666]
  apply div_ne_zero _ (F.coeffNZ 1)
  change oddBetaRow666 R.T i (oldAxis j)≠0
  rw [hVR]
  simpa [basisE] using hv0

theorem col_BC_point:F.normalizedCol 1∈K∙(basisE (oldAxis (flipOld666 j)):V):=by
  let i:=oddBindex666 j 1
  have hi:i∈oddSetsC (flipOld666 j):=by fin_cases j <;> decide
  have hp:=R.oldC_U_point666 (flipOld666 j) i hi
  obtain ⟨v,hv⟩:=pointBank_outer_exists (basisE (oldAxis (flipOld666 j))) (R.T.U i) hp
  have he:=F.U_central_column 1
  rw [hv,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at he
  rw [normalizedCol,←he]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem normalizedCol_central_nonzero (D:OddSixAxes666 R) (k:Fin 3)
    (hk:k≠1):F.normalizedCol k 2≠0:=by
  have hi:oddBindex666 j k∉oddCunion:=by fin_cases j <;> fin_cases k <;> first | contradiction | decide
  intro hz
  have hcol:F.col k 2=0:=(mul_eq_zero.mp hz).resolve_left (F.coeffNZ k)
  have he:wRow R.T.rotate (basisE 2) (oddBindex666 j k)=0:=by
    change Matrix.vecMul (basisE 2) (R.T.U (oddBindex666 j k))=0
    rw [F.Ueq,Matrix.vecMul_vecMulVec]
    have hd:dotProduct (basisE 2) (F.col k)=0:=by simpa [basisE,dotProduct] using hcol
    rw [hd,zero_smul]
  exact hi ((D.Urow _).mp he)

theorem normalizedCol_solo_old_zero:F.normalizedCol 2 (oldAxis j)=0:=by
  let i:=oddBindex666 j 2
  let a:=flipOld666 j
  have hn:i∉oddSetsA a:=by fin_cases j <;> decide
  have hα:R.T.alpha (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) i=0:=by
    by_contra he
    have ha:i∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))):=by
      have hz:R.T.rotate.gamma (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) i≠0:=he
      simpa [activeSlice] using hz
    rw [R.Aeq] at ha
    exact hn ha
  change R.T.alpha (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) (oddBindex666 j 2)=0 at hα
  rw [M3Twin.alpha_outer_eval,F.Ueq,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hα
  have hd:dotProduct (basisE (oppositeAxis j):V) (basisE (oldAxis a))=1:=by fin_cases j <;> simp [a,flipOld666,basisE,dotProduct,oldAxis,oppositeAxis]
  rw [hd,one_smul] at hα
  have hcol:F.col 2 (oldAxis j)=0:=by
    have hp:oppositeAxis a=oldAxis j:=by fin_cases j <;> rfl
    rw [hp] at hα
    simpa [basisE,dotProduct] using hα
  simp [normalizedCol,hcol]

theorem normalizedCol_AB_old_nonzero:F.normalizedCol 0 (oldAxis j)≠0:=by
  let i:=oddBindex666 j 0
  let a:=flipOld666 j
  have hi:i∈oddSetsA a:=by fin_cases j <;> decide
  have hα:R.T.alpha (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) i≠0:=by
    have ha:i∈activeSlice R.T.rotate (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))):=by rwa [R.Aeq]
    change R.T.rotate.gamma (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) i≠0
    simpa [activeSlice] using ha
  change R.T.alpha (Matrix.vecMulVec (basisE (oldAxis a)) (basisE (oppositeAxis a))) (oddBindex666 j 0)≠0 at hα
  rw [M3Twin.alpha_outer_eval,F.Ueq,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hα
  have hd:dotProduct (basisE (oppositeAxis j):V) (basisE (oldAxis a))=1:=by fin_cases j <;> simp [a,flipOld666,basisE,dotProduct,oldAxis,oppositeAxis]
  rw [hd,one_smul] at hα
  have hcol:F.col 0 (oldAxis j)≠0:=by
    have hp:oppositeAxis a=oldAxis j:=by fin_cases j <;> rfl
    rw [hp] at hα
    simpa [basisE,dotProduct] using hα
  exact mul_ne_zero (F.coeffNZ 0) hcol

end OddBFrame666

#print axioms OddBFrame666.ratio_AB_zero
#print axioms OddBFrame666.ratio_BC_nonzero
#print axioms OddBFrame666.col_BC_point
#print axioms OddBFrame666.normalizedCol_central_nonzero
#print axioms OddBFrame666.normalizedCol_solo_old_zero
#print axioms OddBFrame666.normalizedCol_AB_old_nonzero
end M3Odd222


/-! Exact source body: OddOldBCorrectionSpaces.lean -/

/-! Exact own and cross correction spaces of a new central B test.
Every own correction has its normalized reciprocal column as central
column. The only possible opposite contribution is the literal
opposite B-solo line. All rank statements are on the actual literal
correction space. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem oddBindex_cross_disjoint666 (j:Fin 2) (k:Fin 3):
    oddBindex666 (flipOld666 j) k∉oddSetsB j:=by fin_cases j <;> fin_cases k <;> decide

theorem opposite_old_beta_zero666 (R:NormalOdd666 K) (j:Fin 2) (k:Fin 3):
    R.T.beta (oldBtest666 j) (oddBindex666 (flipOld666 j) k)=0:=by
  by_contra hn
  have he:oddBindex666 (flipOld666 j) k∈activeSlice R.T.rotate.rotate (oldBtest666 j):=by simpa [activeSlice] using (show R.T.rotate.rotate.gamma (oldBtest666 j) (oddBindex666 (flipOld666 j) k)≠0 from hn)
  rw [oldBtest666,R.Beq] at he
  exact oddBindex_cross_disjoint666 j k he

theorem opposite_new_beta_AB_BC_zero666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (j:Fin 2) (k:Fin 3) (hk:k≠2):
    R.T.beta (newBtest666 j) (oddBindex666 (flipOld666 j) k)=0:=by
  rw [newBtest666,beta_old_test666]
  fin_cases k
  · have hi:oddBindex666 (flipOld666 j) 0∈oddAunion:=by fin_cases j <;> decide
    change oddBetaRow666 R.T (oddBindex666 (flipOld666 j) 0) (oldAxis j)=0
    rw [oddBetaRow666,(D.Vrow _).mpr hi]
    rfl
  · have hi:oddBindex666 (flipOld666 j) 1∈oddSetsC j:=by fin_cases j <;> decide
    exact oldC_beta_zero666 R j j _ hi rfl
  · exact False.elim (hk rfl)

theorem oddBindex_solo666 (j:Fin 2):oddBindex666 j 2=oddBsolo666 j:=by fin_cases j <;> rfl

namespace OddBFrame666
variable {R:NormalOdd666 K} {j:Fin 2} (F:OddBFrame666 R j)

def ownCorrection (k:Fin 3):M:=Matrix.vecMulVec (F.normalizedCol k)
  (basisE 2-F.ratio k•basisE (oppositeAxis j))

def ownSpace:Submodule K M:=Submodule.span K (Set.range F.ownCorrection)

def crossCoeff (_F:OddBFrame666 R j):K:=R.T.beta (newBtest666 j) (oddBsolo666 (flipOld666 j))

noncomputable def crossSpace:Submodule K M:=
  if F.crossCoeff=0 then ⊥ else K∙R.T.U (oddBsolo666 (flipOld666 j))

theorem own_eq (k:Fin 3):Bcorrection666 R.T j (oddBindex666 j k)=F.ownCorrection k:=F.correction_eq k

theorem own_central (k:Fin 3):(F.ownCorrection k).mulVec (basisE 2)=F.normalizedCol k:=by
  rw [ownCorrection,Matrix.vecMulVec_mulVec,op_smul_eq_smul]
  have h:dotProduct ((basisE (2:Fin 3):V)-F.ratio k•basisE (oppositeAxis j)) (basisE 2)=1:=by
    fin_cases j <;> simp [basisE,dotProduct,Fin.sum_univ_three,oppositeAxis,oldAxis]
  rw [h,one_smul]

theorem own_independent:LinearIndependent K F.ownCorrection:=by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc k
  have he:=congrArg (rightApply (basisE 2)) hc
  rw [map_sum] at he
  simp only [map_smul,map_zero] at he
  change (∑k:Fin 3,c k•((F.ownCorrection k).mulVec (basisE 2)))=0 at he
  simp_rw [F.own_central] at he
  exact Fintype.linearIndependent_iff.mp F.normalizedCols_independent c he k

theorem own_rank:Module.finrank K F.ownSpace=3:=by
  rw [ownSpace,finrank_span_eq_card F.own_independent,Fintype.card_fin]

theorem own_central_injective (A:M) (hA:A∈F.ownSpace) (h0:A.mulVec (basisE 2)=0):A=0:=by
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hA
  have he:=congrArg (rightApply (basisE 2)) hc
  rw [map_sum] at he
  simp only [map_smul] at he
  change (∑k:Fin 3,c k•((F.ownCorrection k).mulVec (basisE 2)))=A.mulVec (basisE 2) at he
  simp_rw [F.own_central] at he
  rw [h0] at he
  have hz:=Fintype.linearIndependent_iff.mp F.normalizedCols_independent c he
  rw [←hc]
  simp [hz]

theorem cross_central_zero (D:OddSixAxes666 R) (A:M) (hA:A∈F.crossSpace):A.mulVec (basisE 2)=0:=by
  classical
  by_cases h:F.crossCoeff=0
  · rw [crossSpace,if_pos h,Submodule.mem_bot] at hA
    rw [hA,Matrix.zero_mulVec]
  · rw [crossSpace,if_neg h] at hA
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hA
    rw [←hc,Matrix.smul_mulVec,(D.Ucol _).mpr (by fin_cases j <;> decide),smul_zero]

theorem own_cross_disjoint (D:OddSixAxes666 R):Disjoint F.ownSpace F.crossSpace:=by
  apply Submodule.disjoint_def.mpr
  exact fun A hA hB=>F.own_central_injective A hA (F.cross_central_zero D A hB)

theorem correction_space_eq (D:OddSixAxes666 R):
    oldResidualCorrectionBank666 R.T j=F.ownSpace⊔F.crossSpace:=by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change Bcorrection666 R.T j i.val∈F.ownSpace⊔F.crossSpace
    by_cases hi:i.val∈oddSetsB j
    · obtain ⟨k,hk⟩:=oddBindex_cover666 j i hi
      rw [←hk,F.own_eq]
      exact (show F.ownSpace≤F.ownSpace⊔F.crossSpace from le_sup_left) (Submodule.subset_span ⟨k,rfl⟩)
    · have hother:i.val∈oddSetsB (flipOld666 j):=by fin_cases j <;> rcases Finset.mem_union.mp i.property with hh|hh <;> first | exact hh | exact False.elim (hi hh)
      obtain ⟨k,hk⟩:=oddBindex_cover666 (flipOld666 j) i hother
      rw [←hk,Bcorrection666,opposite_old_beta_zero666,zero_smul,zero_sub]
      by_cases hk2:k=2
      · subst k
        rw [oddBindex_solo666]
        change -(F.crossCoeff•R.T.U (oddBsolo666 (flipOld666 j)))∈F.ownSpace⊔F.crossSpace
        by_cases hc:F.crossCoeff=0
        · rw [hc,zero_smul,neg_zero];exact Submodule.zero_mem _
        · apply (show F.crossSpace≤F.ownSpace⊔F.crossSpace from le_sup_right)
          rw [crossSpace,if_neg hc]
          exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      · rw [opposite_new_beta_AB_BC_zero666 R D j k hk2,zero_smul,neg_zero]
        exact Submodule.zero_mem _
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      rw [←F.own_eq]
      exact Submodule.subset_span ⟨⟨oddBindex666 j k,by fin_cases j <;> fin_cases k <;> decide⟩,rfl⟩
    · by_cases hc:F.crossCoeff=0
      · rw [crossSpace,if_pos hc];exact bot_le
      · rw [crossSpace,if_neg hc]
        apply (Submodule.span_singleton_le_iff_mem _ _).mpr
        have hi:oddBindex666 (flipOld666 j) 2∈oddBunion:=by fin_cases j <;> decide
        have hm:Bcorrection666 R.T j (oddBindex666 (flipOld666 j) 2)∈oldResidualCorrectionBank666 R.T j:=Submodule.subset_span ⟨⟨_,hi⟩,rfl⟩
        rw [Bcorrection666,opposite_old_beta_zero666,zero_smul,zero_sub,oddBindex_solo666] at hm
        apply (Submodule.smul_mem_iff _ hc).mp
        simpa [crossCoeff] using Submodule.neg_mem _ hm

theorem correction_rank (D:OddSixAxes666 R):
    Module.finrank K (oldResidualCorrectionBank666 R.T j)=if F.crossCoeff=0 then 3 else 4:=by
  classical
  rw [F.correction_space_eq D]
  have he:=Submodule.finrank_sup_add_finrank_inf_eq F.ownSpace F.crossSpace
  rw [(F.own_cross_disjoint D).eq_bot,finrank_bot,F.own_rank] at he
  by_cases h:F.crossCoeff=0
  · have hc:Module.finrank K F.crossSpace=0:=by rw [crossSpace,if_pos h,finrank_bot]
    rw [hc] at he
    rw [if_pos h]
    omega
  · have hn:R.T.U (oddBsolo666 (flipOld666 j))≠0:=minimal_U_nonzero (exact_minimal21 R.exact (by simp)) _
    have hc:Module.finrank K F.crossSpace=1:=by rw [crossSpace,if_neg h,finrank_span_singleton hn]
    rw [hc] at he
    rw [if_neg h]
    omega

end OddBFrame666

#print axioms OddBFrame666.own_independent
#print axioms OddBFrame666.correction_space_eq
#print axioms OddBFrame666.correction_rank
end M3Odd222


/-! Exact source body: OddOldUUnion.lean -/

/-! The two native old-coordinate residual banks cover every literal J
label. A zero old profile has already been removed by definition,
and each old C-solo has its required nonzero reciprocal coordinate. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem old_residual_has_beta666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (i:Fin 21)
    (hi:i∈oldResidual666 R.T):∃j:Fin 2,R.T.beta (newBtest666 j) i≠0:=by
  rcases Finset.mem_union.mp hi with hN|hC
  · by_contra! h
    have hh:i∈oldEmpty666 R.T:=by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hN).1,?_,?_⟩
      · have hh:=h 0
        rw [newBtest666,beta_old_test666] at hh
        exact hh
      · have hh:=h 1
        rw [newBtest666,beta_old_test666] at hh
        exact hh
    exact (Finset.mem_sdiff.mp hN).2 hh
  · rcases Finset.mem_insert.mp hC with h0|h1
    · subst i
      exact ⟨1,by simpa [newBtest666,beta_old_test666,flipOld666] using old_Csolo_beta_nonzero666 R D 1⟩
    · have h':i=oddCsolo666 1:=Finset.mem_singleton.mp h1
      subst i
      exact ⟨0,by simpa [newBtest666,beta_old_test666,flipOld666] using old_Csolo_beta_nonzero666 R D 0⟩

theorem old_residual_active_union666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    oldResidualActive666 R.T 0∪oldResidualActive666 R.T 1=oldResidual666 R.T:=by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_union.mp hi with h|h <;> exact (Finset.mem_filter.mp h).1
  · intro hi
    obtain ⟨j,hj⟩:=old_residual_has_beta666 R D i hi
    fin_cases j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hj⟩)

theorem activeU_union_exact666 (T:Tape) (L J:Finset (Fin 21)):
    activeU T (L∪J)=activeU T L⊔activeU T J:=by
  apply le_antisymm (activeU_union_le730 T L J)
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T _ i (Finset.mem_union_left _ i.property)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T _ i (Finset.mem_union_right _ i.property)

theorem old_residual_U_correction_union666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (hLI:LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val)):
    activeU R.T (oldResidual666 R.T)=oldResidualCorrectionBank666 R.T 0⊔oldResidualCorrectionBank666 R.T 1:=by
  rw [←old_residual_active_union666 R D,activeU_union_exact666,old_residual_U_exact666 R D 0 hLI,
    old_residual_U_exact666 R D 1 hLI]

theorem old_residual_U_rank666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (he:(oldEmpty666 R.T).Nonempty) (h3:Module.finrank K (directedOldProduct666 R.T)=3):
    Module.finrank K (activeU R.T (oldResidual666 R.T))+(oldEmpty666 R.T).card=8:=by
  rw [old_residual_U_eq666 R D]
  exact old_nonempty_U_rank666 R D he h3

theorem both_cross_in_residual666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (F:∀j:Fin 2,OddBFrame666 R j)
    (hLI:LinearIndependent K (fun i:{i // i∈oldResidual666 R.T}=>R.T.W i.val))
    (hNZ:∀j,(F j).crossCoeff≠0) (j:Fin 2):
    R.T.U (oddBsolo666 (flipOld666 j))∈activeU R.T (oldResidual666 R.T):=by
  have hh:R.T.U (oddBsolo666 (flipOld666 j))∈(F j).crossSpace:=by
    rw [OddBFrame666.crossSpace,if_neg (hNZ j)]
    exact Submodule.mem_span_singleton_self _
  have hx:R.T.U (oddBsolo666 (flipOld666 j))∈oldResidualCorrectionBank666 R.T j:=by
    rw [(F j).correction_space_eq D]
    exact (show (F j).crossSpace≤(F j).ownSpace⊔(F j).crossSpace from le_sup_right) hh
  rw [old_residual_U_correction_union666 R D hLI]
  fin_cases j
  · exact (show oldResidualCorrectionBank666 R.T 0≤oldResidualCorrectionBank666 R.T 0⊔oldResidualCorrectionBank666 R.T 1 from le_sup_left) hx
  · exact (show oldResidualCorrectionBank666 R.T 1≤oldResidualCorrectionBank666 R.T 0⊔oldResidualCorrectionBank666 R.T 1 from le_sup_right) hx

#print axioms old_residual_active_union666
#print axioms old_residual_U_correction_union666
#print axioms old_residual_U_rank666
#print axioms both_cross_in_residual666
end M3Odd222

