import RegularI5JordanHalfGroups
import RegularI5RightGroupFrame
/-! In the direct left-selector frame each fixed projective right
class has a physical binary dual frame. These testers vanish on all
other ACTIVE labels. No claim is made about an inactive label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def jordanRightGroup (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (v:Fin 3→K):Finset I:=by
  classical
  exact G.filter (fun i=>(T.V i).mulVec (unitVec 0)≠0∧(T.V i).mulVec (unitVec 0)∈K∙v)

theorem mem_jordanRightGroup (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (v:Fin 3→K) (i:I):
    i∈jordanRightGroup T G v↔i∈G∧(T.V i).mulVec (unitVec 0)≠0∧(T.V i).mulVec (unitVec 0)∈K∙v:=by
  classical
  simp [jordanRightGroup]

def jordanDualFrameTest (p:Fin 2×Fin 2→K):Matrix (Fin 3) (Fin 3) K:=
  jordanBinaryLift (Matrix.of fun i j=>p (j,i))

theorem jordanDualFrameTest_gamma (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (p:Fin 2×Fin 2→K) (i:I):
    T.gamma (jordanDualFrameTest p) i=dotProduct p (jordanHalfLeft (T.W i)):=by
  rw [jordanDualFrameTest,jordanBinary_gamma_pair]
  simp [tracePairLin,dotProduct,Fintype.sum_prod_type,jordanHalfLeft,jordanBinaryCut_apply,Fin.sum_univ_two,mul_comm,Matrix.of_apply]
  ring

theorem jordanDualFrameTest_edges (p:Fin 2×Fin 2→K):
    (jordanDualFrameTest p).mulVec (unitVec 0)=0∧Matrix.vecMul (unitVec 0) (jordanDualFrameTest p)=0:=by
  constructor <;>funext j <;>fin_cases j <;>simp [jordanDualFrameTest,jordanBinaryLift,jordanBinaryLiftRaw,unitVec,Matrix.mulVec,Matrix.vecMul,dotProduct_single_one,single_dotProduct,Matrix.of_apply]

structure JordanRightGroupFrame
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (v:Fin 3→K) where
  d:ℕ
  hd:1≤d∧d≤3
  C:Fin d→Matrix (Fin 3) (Fin 3) K
  e:Fin d→jordanRightGroup T G v
  hC:∀ j,(C j).mulVec (unitVec 0)=0∧Matrix.vecMul (unitVec 0) (C j)=0
  hOff:∀ j i,i∈G→i∉jordanRightGroup T G v→(T.V i).mulVec (unitVec 0)=0∨T.gamma (C j) i=0
  hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0
  hHalf:Module.finrank K ((labelSpan (K:=K) T.W (jordanRightGroup T G v)).map jordanBinaryCut)≤d

open Classical in
theorem JordanHalfGroupFrame.right_group_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z 1 rankOneJordanUnit} {G:Finset I}
    (FR:JordanHalfGroupFrame c G) (j0:Fin 3):
    ∃ B:JordanRightGroupFrame T G ((T.V (FR.e j0)).mulVec (unitVec 0)),
      B.d=(Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec (unitVec 0)∈K∙(T.V (FR.e j0)).mulVec (unitVec 0))).card :=by
  classical
  let k:=unitVec (K:=K) 0
  let v:=(T.V (FR.e j0)).mulVec k
  let J:=jordanRightGroup T G v
  let B:=Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec k∈K∙v)
  let d:=B.card
  have hB0:j0∈B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,Submodule.mem_span_singleton_self v⟩
  have hd:1≤d∧d≤3:=⟨Finset.card_pos.mpr ⟨j0,hB0⟩,by
    have hh:=Finset.card_le_univ B
    simpa [d] using hh⟩
  let q:B≃Fin d:=Fintype.equivFinOfCardEq (by simp [d])
  let e:Fin d→J:=fun j=>⟨FR.e (q.symm j).val,(mem_jordanRightGroup T G v _).mpr ⟨FR.hG _,FR.hV _,(Finset.mem_filter.mp (q.symm j).property).2⟩⟩
  let C:Fin d→Matrix (Fin 3) (Fin 3) K:=fun j=>jordanDualFrameTest (FR.p (q.symm j).val)
  refine ⟨⟨d,hd,C,e,fun j=>jordanDualFrameTest_edges _,?_,?_,?_⟩,rfl⟩
  · intro j i hi hn
    by_cases hz:(T.V i).mulVec k=0
    · exact Or.inl hz
    · right
      rw [jordanDualFrameTest_gamma]
      by_contra hf
      have hh:=FR.hGroup i hi (q.symm j).val hf
      have hB:((T.V (FR.e (q.symm j).val)).mulVec k)∈K∙v:=(Finset.mem_filter.mp (q.symm j).property).2
      have hmem:(T.V i).mulVec k∈K∙v:=((Submodule.span_singleton_le_iff_mem _ _).mpr hB) hh
      exact hn ((mem_jordanRightGroup T G v i).mpr ⟨hi,hz,hmem⟩)
  · intro j l
    change T.gamma (jordanDualFrameTest (FR.p (q.symm j).val)) (FR.e (q.symm l).val)=_
    rw [jordanDualFrameTest_gamma,FR.hp]
    by_cases he:j=l
    · simp [he]
    · have hne:(q.symm j).val≠(q.symm l).val:=fun he'=>he (q.symm.injective (Subtype.ext he'))
      simp [hne,he]
  · let L:=Submodule.span K (Set.range (fun j:B=>jordanHalfLeft (T.W (FR.e j.val))))
    have hL:Module.finrank K L≤d:=by
      have hh:=finrank_range_le_card (R:=K) (fun j:B=>jordanHalfLeft (T.W (FR.e j.val)))
      rw [Fintype.card_coe] at hh
      exact hh
    let H:=((labelSpan (K:=K) T.W J).map jordanBinaryCut).map jordanHalfFunction
    have hHL:H≤L:=by
      dsimp [H]
      rw [labelSpan,Submodule.map_span,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro M ⟨W,⟨X,⟨i,rfl⟩,rfl⟩,rfl⟩
      change jordanHalfLeft (T.W i.val)∈L
      have hi:=(mem_jordanRightGroup T G v i.val).mp i.property
      rw [FR.hLeft i.val hi.1 hi.2.1]
      apply Submodule.sum_mem
      intro j hj
      by_cases hz:dotProduct (FR.p j) (jordanHalfLeft (T.W i.val))=0
      · rw [hz,zero_smul];exact Submodule.zero_mem _
      · have hh:=FR.hGroup i.val hi.1 j hz
        have hn:j∈B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,same_nonzero_ray _ _ _ hi.2.1 (FR.hV j) hh hi.2.2⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hn⟩,rfl⟩)
    have hh:Module.finrank K H≤d:=(Submodule.finrank_mono hHL).trans hL
    change Module.finrank K (((labelSpan (K:=K) T.W J).map jordanBinaryCut).map jordanHalfFunction)≤d at hh
    rw [←(Submodule.equivMapOfInjective _ jordanHalfFunction_injective _).finrank_eq] at hh
    exact hh

#print axioms jordanDualFrameTest_gamma
#print axioms jordanDualFrameTest_edges
#print axioms JordanHalfGroupFrame.right_group_frame
end M3Atoms
