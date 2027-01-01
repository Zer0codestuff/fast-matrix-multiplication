import OddOldEmptyDelete
import LiteralFiveCapacity
import FullPointSixCapacity

/-! Exact source body: OddOldResidualW.lean -/

/-! Direct rank-nullity for the old-empty residual W bank. The full
native six-dimensional old B column bank is contained in the original
residual, by exact B A with A supported at the central input. The
literal central row image has dimension at least d. No lower bound on
an arbitrarily projected tape is invoked. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldResidual666 (T:Tape):Finset (Fin 21):=oldNonempty666 T∪{oddCsolo666 0,oddCsolo666 1}

theorem old_B_alpha_central_zero666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (a:V) (i:Fin 21) (hi:i∈oddBunion):
    R.T.alpha (Matrix.vecMulVec (basisE 2) a) i=0:=by
  rw [M3Twin.alpha_outer_eval,(D.Ucol i).mpr hi,dotProduct_zero]

theorem old_residual_test_support666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (j:Fin 2) (a:V) (i:Fin 21) (hi:i∉oldResidual666 R.T):
    R.T.alpha (Matrix.vecMulVec (basisE 2) a) i *
      R.T.beta (Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)) i=0:=by
  classical
  rcases known_directed_support666 i with hN|hA|hB|h0|h1
  · have hE:i∈oldEmpty666 R.T:=by
      by_contra hn
      exact hi (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hN,hn⟩))
    rw [beta_old_test666]
    have hz:oddBetaRow666 R.T i (oldAxis j)=0:=by
      fin_cases j
      · exact (Finset.mem_filter.mp hE).2.1
      · exact (Finset.mem_filter.mp hE).2.2
    rw [hz,mul_zero]
  · rw [beta_old_test666,oddBetaRow666,(D.Vrow i).mpr hA]
    simp
  · rw [old_B_alpha_central_zero666 R D a i hB,zero_mul]
  · exact False.elim (hi (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl h0))))
  · exact False.elim (hi (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1)))))

set_option maxHeartbeats 600000 in
theorem old_residual_W_pointbank666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2):
    pointBank (Q:=Fin 3) (basisE (oldAxis j):V)≤activeU R.T.rotate.rotate (oldResidual666 R.T):=by
  classical
  intro W hW
  obtain ⟨a,ha⟩:=pointBank_outer_exists (basisE (oldAxis j)) W hW
  let A:M:=Matrix.vecMulVec (basisE 2) a
  let B:M:=Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)
  have he:=R.exact.mul_eq A B
  have hb:B*A=W:=by
    rw [ha]
    ext p q
    simp [A,B,Matrix.mul_apply,Matrix.vecMulVec_apply,basisE,Fin.sum_univ_three]
  rw [hb] at he
  rw [←he]
  apply Submodule.sum_mem
  intro i _
  by_cases hi:i∈oldResidual666 R.T
  · exact Submodule.smul_mem _ _ (activeU_mem R.T.rotate.rotate _ i hi)
  · rw [old_residual_test_support666 R D j a i hi,zero_smul]
    exact Submodule.zero_mem _

set_option maxHeartbeats 600000 in
theorem old_residual_W_rank666 (R:NormalOdd666 K) (D:OddSixAxes666 R):
    6+Module.finrank K (oldGammaSpan666 R.T)≤Module.finrank K (activeU R.T.rotate.rotate (oldResidual666 R.T)):=by
  classical
  let L:=activeU R.T.rotate.rotate (oldResidual666 R.T)
  let f: M→ₗ[K]V:=leftApply (basisE 2)
  let g:=f.domRestrict L
  let P₀:=pointBank (Q:=Fin 3) (basisE (0:Fin 3):V)
  let P₁:=pointBank (Q:=Fin 3) (basisE (1:Fin 3):V)
  let P:=P₀⊔P₁
  have hp:P≤L:=sup_le (old_residual_W_pointbank666 R D 0) (old_residual_W_pointbank666 R D 1)
  have hz:P≤f.ker:=by
    apply sup_le
    · intro W hW
      obtain ⟨a,ha⟩:=pointBank_outer_exists (basisE 0) W hW
      rw [LinearMap.mem_ker,ha,leftApply_eq_vecMul,Matrix.vecMul_vecMulVec]
      simp [basisE,dotProduct,Fin.sum_univ_three]
    · intro W hW
      obtain ⟨a,ha⟩:=pointBank_outer_exists (basisE 1) W hW
      rw [LinearMap.mem_ker,ha,leftApply_eq_vecMul,Matrix.vecMul_vecMulVec]
      simp [basisE,dotProduct,Fin.sum_univ_three]
  let e:P→ₗ[K]g.ker:=
    { toFun:=fun W=>⟨⟨W.val,hp W.property⟩,LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (hz W.property))⟩
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
  have hei:Function.Injective e:=fun x y h=>Subtype.ext (congrArg (fun z:g.ker=>z.val.val) h)
  have hker:=LinearMap.finrank_le_finrank_of_injective hei
  have hne:K∙(basisE (0:Fin 3):V)≠K∙basisE 1:=by
    intro he
    exact oddBasisDistinct (K:=K) 0 1 (by decide) (by rw [←he];exact Submodule.mem_span_singleton_self _)
  have hdis:Disjoint P₀ P₁:=pointBank_disjoint_of_distinct (Q:=Fin 3) (basisE 0:V) (basisE 1) (oddBasisNZ _) (oddBasisNZ _) hne
  have hP:=Submodule.finrank_sup_add_finrank_inf_eq P₀ P₁
  rw [hdis.eq_bot,finrank_bot] at hP
  change Module.finrank K P+0=Module.finrank K P₀+Module.finrank K P₁ at hP
  have h0:Module.finrank K P₀=3:=by rw [show P₀=pointBank (Q:=Fin 3) (basisE 0:V) from rfl,pointBank_finrank _ (oddBasisNZ _),Fintype.card_fin]
  have h1:Module.finrank K P₁=3:=by rw [show P₁=pointBank (Q:=Fin 3) (basisE 1:V) from rfl,pointBank_finrank _ (oddBasisNZ _),Fintype.card_fin]
  have hr:oldGammaSpan666 R.T≤g.range:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨R.T.W i,activeU_mem R.T.rotate.rotate (oldResidual666 R.T) i (Finset.mem_union_left _ i.property)⟩,?_⟩
    change leftApply (basisE 2) (R.T.W i)=wRow R.T (basisE 2) i
    rw [leftApply_eq_vecMul]
    rfl
  have hrg:=Submodule.finrank_mono hr
  have htotal:=LinearMap.finrank_range_add_finrank_ker g
  rw [h0,h1,add_zero] at hP
  have hk:6≤Module.finrank K ↥g.ker:=by
    change Module.finrank K ↥P≤Module.finrank K ↥g.ker at hker
    rw [hP] at hker
    exact hker
  change 6+Module.finrank K ↥(oldGammaSpan666 R.T)≤Module.finrank K ↥L
  calc
    _≤Module.finrank K ↥g.ker+Module.finrank K ↥g.range:=Nat.add_le_add hk hrg
    _=Module.finrank K ↥L:=by rw [add_comm,htotal]

#print axioms old_residual_W_pointbank666
#print axioms old_residual_W_rank666
end M3Odd222


/-! Exact source body: OddOldResidualCorrection.lean -/

/-! Exact two old B row corrections, expressed using the actual
unscaled reciprocal tape. Applying the known old B test and changing
its output row to the central axis gives the native correction of
the new B test. This avoids any assumption about normalizing the
three nonzero old beta coefficients to one. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldBtest666 (j:Fin 2):M:=Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))
def newBtest666 (j:Fin 2):M:=Matrix.vecMulVec (basisE (oldAxis j)) (basisE 2)
def Bcorrection666 (T:Tape) (j:Fin 2) (i:Fin 21):M:=
  T.beta (oldBtest666 j) i•Matrix.vecMulVec ((T.U i).mulVec (basisE (oppositeAxis j))) (basisE 2)-
    T.beta (newBtest666 j) i•T.U i

theorem old_B_test_beta0_outside666 (R:NormalOdd666 K) (j:Fin 2) (i:Fin 21) (hi:i∉oddBunion):
    R.T.beta (oldBtest666 j) i=0:=by
  by_contra hn
  have hh:i∈activeSlice R.T.rotate.rotate (oldBtest666 j):=by
    change R.T.rotate.rotate.gamma (oldBtest666 j) i≠0 at hn
    simpa [activeSlice] using hn
  rw [oldBtest666,R.Beq] at hh
  apply hi
  fin_cases j
  · exact Finset.mem_union_left _ hh
  · exact Finset.mem_union_right _ hh

theorem new_B_test_beta0_other666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (j:Fin 2) (i:Fin 21) (hi:i∉oldResidual666 R.T∪oddBunion):
    R.T.beta (newBtest666 j) i=0:=by
  rw [newBtest666,beta_old_test666]
  rcases known_directed_support666 i with hN|hA|hB|h0|h1
  · have hE:i∈oldEmpty666 R.T:=by
      by_contra hn
      exact hi (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hN,hn⟩)))
    fin_cases j
    · exact (Finset.mem_filter.mp hE).2.1
    · exact (Finset.mem_filter.mp hE).2.2
  · rw [oddBetaRow666,(D.Vrow i).mpr hA];rfl
  · exact False.elim (hi (Finset.mem_union_right _ hB))
  · exact False.elim (hi (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inl h0)))))
  · exact False.elim (hi (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h1))))))

set_option maxHeartbeats 800000 in
theorem old_residual_correction_sum666 (R:NormalOdd666 K) (D:OddSixAxes666 R) (j:Fin 2) (C:M):
    (∑i∈oldResidual666 R.T,(R.T.beta (newBtest666 j) i*R.T.gamma C i)•R.T.U i)=
      ∑i∈oddBunion,R.T.gamma C i•Bcorrection666 R.T j i:=by
  classical
  let T:=R.T
  let f:M→ₗ[K]M:=(outerRightLin (basisE 2)).comp (rightApply (basisE (oppositeAxis j)))
  have he:=R.exact.rotate.mul_eq (oldBtest666 j) C
  have htrans:=congrArg f he
  rw [map_sum] at htrans
  simp only [map_smul] at htrans
  have hnative:f (C*oldBtest666 j)=C*newBtest666 j:=by
    change Matrix.vecMulVec ((C*oldBtest666 j).mulVec (basisE (oppositeAxis j))) (basisE 2)=_
    rw [←Matrix.mulVec_mulVec]
    have hb:(oldBtest666 (K:=K) j).mulVec (basisE (oppositeAxis j))=basisE (oldAxis j):=by
      rw [oldBtest666,Matrix.vecMulVec_mulVec]
      have ht:dotProduct (basisE (oppositeAxis j):V) (basisE (oppositeAxis j))=1:=by fin_cases j <;> simp [basisE,dotProduct]
      rw [ht,op_smul_eq_smul,one_smul]
    rw [hb]
    ext p q
    simp [newBtest666,Matrix.mul_apply,Matrix.mulVec,Matrix.vecMulVec_apply,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hnative] at htrans
  have hnew:=R.exact.rotate.mul_eq (newBtest666 j) C
  let z:=fun i:Fin 21=>(T.beta (newBtest666 j) i*T.gamma C i)•T.U i
  let y:=fun i:Fin 21=>(T.beta (oldBtest666 j) i*T.gamma C i)•f (T.U i)
  have hy:∑i,y i=C*newBtest666 j:=htrans
  have hz:∑i,z i=C*newBtest666 j:=hnew
  rw [←Finset.sum_subset (Finset.subset_univ oddBunion) (fun i _ hi=>by
    change (R.T.beta (oldBtest666 j) i*R.T.gamma C i)•f (R.T.U i)=0
    rw [old_B_test_beta0_outside666 R j i hi,zero_mul,zero_smul])] at hy
  rw [←Finset.sum_subset (Finset.subset_univ (oldResidual666 T∪oddBunion)) (fun i _ hi=>by
    change (R.T.beta (newBtest666 j) i*R.T.gamma C i)•R.T.U i=0
    rw [new_B_test_beta0_other666 R D j i hi,zero_mul,zero_smul])] at hz
  have hdis:Disjoint (oldResidual666 T) oddBunion:=Finset.disjoint_left.mpr (by
    intro i hi hj
    rcases Finset.mem_union.mp hi with hN|hC
    · exact Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddBunion) (Finset.mem_sdiff.mp hN).1 hj
    · exact Finset.disjoint_left.mp (by decide : Disjoint ({oddCsolo666 0,oddCsolo666 1}:Finset (Fin 21)) oddBunion) hC hj)
  rw [Finset.sum_union hdis] at hz
  have hEq:∑i∈oldResidual666 T,z i=(∑i∈oddBunion,y i)-(∑i∈oddBunion,z i):=by
    rw [hy,←hz,add_sub_cancel_right]
  change ∑i∈oldResidual666 T,z i=_
  rw [hEq,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (R.T.beta (oldBtest666 j) i*R.T.gamma C i)•f (R.T.U i)-(R.T.beta (newBtest666 j) i*R.T.gamma C i)•R.T.U i=R.T.gamma C i•Bcorrection666 R.T j i
  rw [Bcorrection666,smul_sub,smul_smul,smul_smul,mul_comm (R.T.gamma C i) (R.T.beta (oldBtest666 j) i),mul_comm (R.T.gamma C i) (R.T.beta (newBtest666 j) i)]
  rfl

#print axioms old_residual_correction_sum666
end M3Odd222


/-! Exact source body: OddOldGammaLift.lean -/

/-! Literal W matrices with the two old C tests zero and a fixed
central-row restriction have dimension at most 4+d. This direct
coordinate injection does not assert an ordinary span-six bound. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive M3Twin M3Integration
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oldGammaLift666 (L:Submodule K V):Submodule K M where
  carrier:={W|(fun j=>W 2 j)∈L∧W 0 1=0∧W 1 0=0}
  zero_mem':=⟨Submodule.zero_mem _,rfl,rfl⟩
  add_mem':=by
    intro W X hW hX
    exact ⟨Submodule.add_mem _ hW.1 hX.1,by simp [Matrix.add_apply,hW.2.1,hX.2.1],
      by simp [Matrix.add_apply,hW.2.2,hX.2.2]⟩
  smul_mem':=by
    intro c W hW
    exact ⟨Submodule.smul_mem _ c hW.1,by simp [Matrix.smul_apply,hW.2.1],
      by simp [Matrix.smul_apply,hW.2.2]⟩

def oldTopCoord666 (W:M):Fin 4→K:=![W 0 0,W 0 2,W 1 1,W 1 2]

def oldGammaLiftCoord666 (L:Submodule K V):(oldGammaLift666 L)→ₗ[K]((Fin 4→K)×L) where
  toFun W:=(oldTopCoord666 W.val,⟨fun j=>W.val 2 j,W.property.1⟩)
  map_add':=by
    intro W X
    apply Prod.ext
    · funext j;fin_cases j <;>rfl
    · apply Subtype.ext;funext j;rfl
  map_smul':=by
    intro c W
    apply Prod.ext
    · funext j;fin_cases j <;>rfl
    · apply Subtype.ext;funext j;rfl

theorem oldGammaLiftCoord_injective666 (L:Submodule K V):Function.Injective (oldGammaLiftCoord666 L):=by
  intro W X h
  have htop:=congrArg Prod.fst h
  have hrow:=congrArg (fun p:((Fin 4→K)×L)=>p.2.val) h
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun htop 0
  · exact W.property.2.1.trans X.property.2.1.symm
  · exact congrFun htop 1
  · exact W.property.2.2.trans X.property.2.2.symm
  · exact congrFun htop 2
  · exact congrFun htop 3
  · exact congrFun hrow 0
  · exact congrFun hrow 1
  · exact congrFun hrow 2

theorem oldGammaLift_rank666 (L:Submodule K V):
    Module.finrank K (oldGammaLift666 L)≤4+Module.finrank K L:=by
  have he:=LinearMap.finrank_le_finrank_of_injective (oldGammaLiftCoord_injective666 L)
  rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  exact he

theorem oldGammaLift_fullrow666 (L:Submodule K V) (hL:(basisE (2:Fin 3):V)∈L):
    rowOnlyBank (K∙(basisE (2:Fin 3):V))≤oldGammaLift666 L:=by
  intro W hW
  constructor
  · exact (show K∙(basisE (2:Fin 3):V)≤L from (Submodule.span_singleton_le_iff_mem _ _).mpr hL) (hW 2)
  · constructor
    · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hW 0)
      simpa [basisE] using (congrFun hc 1).symm
    · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hW 1)
      simpa [basisE] using (congrFun hc 0).symm

def oldB_nonC666:Finset (Fin 21):=oddBunion\oddCunion

theorem old_w_entry_zero666 (R:NormalOdd666 K) (i:Fin 21) (hi:i∉oddCunion):
    R.T.W i 0 1=0∧R.T.W i 1 0=0:=by
  have h(j:Fin 2):R.T.gamma (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))) i=0:=by
    have hh:i∉activeSlice R.T (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j))):=by
      rw [R.Ceq]
      intro hh
      apply hi
      fin_cases j
      · exact Finset.mem_union_left _ hh
      · exact Finset.mem_union_right _ hh
    simpa [activeSlice] using hh
  have h0:=h 0
  have h1:=h 1
  have he0:R.T.gamma (Matrix.vecMulVec (basisE 0) (basisE 1)) i=R.T.W i 1 0:=by
    rw [gamma_outer_wRow]
    simp [wRow,Matrix.vecMul,dotProduct,basisE]
  have he1:R.T.gamma (Matrix.vecMulVec (basisE 1) (basisE 0)) i=R.T.W i 0 1:=by
    rw [gamma_outer_wRow]
    simp [wRow,Matrix.vecMul,dotProduct,basisE]
  exact ⟨he1.symm.trans h1,he0.symm.trans h0⟩

theorem old_gamma_lift_members666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (i:Fin 21) (hi:i∈oldNonempty666 R.T∪oldB_nonC666):
    R.T.W i∈oldGammaLift666 (oldGammaSpan666 R.T):=by
  have hC:i∉oddCunion:=by
    rcases Finset.mem_union.mp hi with hN|hB
    · exact fun hz=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oddCunion) (Finset.mem_sdiff.mp hN).1 hz
    · exact (Finset.mem_sdiff.mp hB).2
  have he:=old_w_entry_zero666 R i hC
  refine ⟨?_,he⟩
  have hrow:(fun j=>R.T.W i 2 j)=wRow R.T (basisE 2) i:=by
    funext j
    simp [wRow,Matrix.vecMul,dotProduct,basisE]
  rw [hrow]
  rcases Finset.mem_union.mp hi with hn|hb
  · exact Submodule.subset_span ⟨⟨i,hn⟩,rfl⟩
  · rw [(D.Wrow i).mpr (Finset.mem_sdiff.mp hb).1]
    exact Submodule.zero_mem _

theorem old_gamma_lift_count666 (T:Tape):
    (oldNonempty666 T∪oldB_nonC666).card+(oldEmpty666 T).card=13:=by
  have hdis:Disjoint (oldNonempty666 T) oldB_nonC666:=Finset.disjoint_left.mpr
    (fun i hi hj=>Finset.disjoint_left.mp (by decide : Disjoint oddUnknown666 oldB_nonC666) (Finset.mem_sdiff.mp hi).1 hj)
  have hc:oldB_nonC666.card=4:=by decide
  rw [Finset.card_union_of_disjoint hdis,hc]
  have he:=old_nonempty_card666 T
  omega

theorem old_gamma_rank_one_empty_four666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (h1:Module.finrank K (oldGammaSpan666 R.T)=1):(oldEmpty666 R.T).card=4:=by
  let L:=oldGammaLift666 (oldGammaSpan666 R.T)
  let G:=oldNonempty666 R.T∪oldB_nonC666
  have hdim:=oldGammaLift_rank666 (oldGammaSpan666 R.T)
  rw [h1] at hdim
  have hcap:=literalFiveCapacity_W R.exact (by simp) (by simp) (by simp) (by simp) G (by
    have he:activeU R.T.rotate.rotate G≤L:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact old_gamma_lift_members666 R D i i.property
    exact (Submodule.finrank_mono he).trans hdim)
  have hc:=old_gamma_lift_count666 R.T
  change G.card+(oldEmpty666 R.T).card=13 at hc
  have he:=oldEmpty_literal_cap666 R D
  omega

theorem old_gamma_plane_central_guard666 (R:NormalOdd666 K) (D:OddSixAxes666 R)
    (h2:Module.finrank K (oldGammaSpan666 R.T)=2)
    (hc:(basisE (2:Fin 3):V)∈oldGammaSpan666 R.T):3≤(oldEmpty666 R.T).card:=by
  let L:=oldGammaLift666 (oldGammaSpan666 R.T)
  let G:=oldNonempty666 R.T∪oldB_nonC666
  have hdim:=oldGammaLift_rank666 (oldGammaSpan666 R.T)
  rw [h2] at hdim
  have hcap:=exact_fullrow_six_capacity R.T.rotate R.exact.rotate (by simp) (basisE 2) (oddBasisNZ _) L
    (oldGammaLift_fullrow666 _ hc) hdim G (fun i hi=>old_gamma_lift_members666 R D i hi)
  have he:=old_gamma_lift_count666 R.T
  change G.card+(oldEmpty666 R.T).card=13 at he
  omega

#print axioms oldGammaLift_rank666
#print axioms old_gamma_lift_members666
#print axioms old_gamma_rank_one_empty_four666
#print axioms old_gamma_plane_central_guard666
end M3Odd222

