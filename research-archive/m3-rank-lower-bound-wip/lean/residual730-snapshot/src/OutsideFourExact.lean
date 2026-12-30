import OutsideSliceBanks
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
/-! Exact four-label outside bank, derived by two native dual probes.
The old station and new rank-one test have independent rows and columns. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3Conductor
variable {K P Q S I : Type*} [Field K] [Infinite K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

theorem activeU_singleton730 (T:MatrixTape K P Q S I) (l:I) :
    activeU T ({l}:Finset I)=K∙T.U l := by
  unfold activeU
  congr 1
  ext M
  constructor
  · rintro ⟨i,rfl⟩
    have hh:i.val=l:=Finset.mem_singleton.mp i.property
    simp [hh]
  · intro hm
    have he:M=T.U l:=by simpa using hm
    exact ⟨⟨l,by simp⟩,he.symm⟩

theorem outside_four_exact {T:MatrixTape K P Q S I} (h:T.BrentExact)
    (a0 a1:P→K) (r0 r1:S→K) (ha0:a0≠0) (ha1:a1≠0) (hr0:r0≠0) (hr1:r1≠0)
    (hac:K∙a1≠K∙a0) (hrc:K∙r1≠K∙r0)
    (hq:Fintype.card Q=3)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r0)).card=3)
    (h5:5≤(activeSlice T (Matrix.vecMulVec a1 r1)).card)
    (h4:(activeSlice T (Matrix.vecMulVec a1 r1)\activeSlice T (Matrix.vecMulVec a0 r0)).card≤4) :
    let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
    let G1:=activeSlice T (Matrix.vecMulVec a1 r1)
    let O:=G1\G0
    ∃ l:I,G1∩G0={l} ∧ O.card=4 ∧
      activeU T O=pointBank a1⊔K∙T.U l ∧
      LinearIndependent K (fun i:{j // j∈O}=>T.U i.val) := by
  classical
  let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
  let G1:=activeSlice T (Matrix.vecMulVec a1 r1)
  let O:=G1\G0
  let R:=G1∩G0
  have hp0:activeU T G0=pointBank a0:=rankOne_support3_bank h a0 r0 ha0 hr0 hq h3
  have hli0:LinearIndependent K (fun i:{j // j∈G0}=>T.U i.val) := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card {j // j∈G0}=Module.finrank K (activeU T G0)
    rw [Fintype.card_coe,hp0,pointBank_finrank a0 ha0,hq]
    exact h3
  let inc:{j // j∈R}→{j // j∈G0}:=fun i=>⟨i.val,(Finset.mem_inter.mp i.property).2⟩
  have hinc:Function.Injective inc:=fun i j he=>Subtype.ext (congrArg (fun x:{j // j∈G0}=>x.val) he)
  have hliR:LinearIndependent K (fun i:{j // j∈R}=>T.U i.val):=hli0.comp inc hinc
  have hRdim:Module.finrank K (activeU T R)=R.card:=by
    rw [activeU,finrank_span_eq_card hliR,Fintype.card_coe]
  have hR0:activeU T R≤pointBank a0:=by
    rw [←hp0]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact activeU_mem T G0 i.val (Finset.mem_inter.mp i.property).2
  have hd:Disjoint (pointBank (Q:=Q) a1) (activeU T R):=
    (pointBank_disjoint_of_distinct a1 a0 ha1 ha0 hac).mono_right hR0
  have hr10:r1∉K∙r0:=line_not_mem_other r1 r0 hr1 hr0 hrc
  have hr01:r0∉K∙r1:=line_not_mem_other r0 r1 hr0 hr1 hrc.symm
  have hnew:pointBank (Q:=Q) a1≤activeU T O:=
    outside_new_pointbank h a0 a1 r0 r1 ha0 hr0 hq h3 hr10
  have hold:activeU T R≤activeU T O:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact outside_old_active_mem h a0 a1 r0 r1 ha0 hr0 hq h3 hr01 i.val
      (Finset.mem_inter.mp i.property).2 (Finset.mem_inter.mp i.property).1
  have hh:pointBank a1⊔activeU T R≤activeU T O:=sup_le hnew hold
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq (pointBank (Q:=Q) a1) (activeU T R)
  rw [hd.eq_bot,finrank_bot,add_zero,pointBank_finrank a1 ha1,hq,hRdim] at hdim
  have hlow:=Submodule.finrank_mono hh
  rw [hdim] at hlow
  have hup:=activeU_finrank_le T O
  have he:O.card+R.card=G1.card:=Finset.card_sdiff_add_card_inter G1 G0
  have ho:O.card≤4:=h4
  have hg:5≤G1.card:=h5
  have hR:R.card=1:=by omega
  have hO:O.card=4:=by omega
  have hUdim:Module.finrank K (activeU T O)=4:=by omega
  obtain ⟨l,hl⟩:=Finset.card_eq_one.mp hR
  have hEq: activeU T O=pointBank a1⊔activeU T R:=by
    apply (Submodule.eq_of_le_of_finrank_le hh _).symm
    rw [hUdim,hdim,hR]
  have hli:LinearIndependent K (fun i:{j // j∈O}=>T.U i.val):=by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card {j // j∈O}=Module.finrank K (activeU T O)
    rw [Fintype.card_coe,hO,hUdim]
  refine ⟨l,hl,hO,?_,hli⟩
  rw [hEq,hl,activeU_singleton730]

#print axioms activeU_singleton730
#print axioms outside_four_exact
end M3Low223
