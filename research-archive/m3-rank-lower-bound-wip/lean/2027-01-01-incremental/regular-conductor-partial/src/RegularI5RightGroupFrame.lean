import RegularI5HalfGroups
/-! In the direct left-selector frame each fixed projective right
class has a physical binary dual frame. These testers vanish on all
other ACTIVE labels. No claim is made about an inactive label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

noncomputable def semiRightGroup (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (v:Fin 3→K):Finset I:=by
  classical
  exact G.filter (fun i=>(T.V i).mulVec (unitVec 2)≠0∧(T.V i).mulVec (unitVec 2)∈K∙v)

theorem mem_semiRightGroup (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (v:Fin 3→K) (i:I):
    i∈semiRightGroup T G v↔i∈G∧(T.V i).mulVec (unitVec 2)≠0∧(T.V i).mulVec (unitVec 2)∈K∙v:=by
  classical
  simp [semiRightGroup]

theorem same_nonzero_ray (x y z:Fin 3→K) (hx:x≠0) (hy:y≠0) (hxY:x∈K∙y) (hxZ:x∈K∙z):y∈K∙z:=by
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hxY
  have ht0:t≠0:=fun he=>hx (by rw [he,zero_smul] at ht;exact ht.symm)
  have he:t⁻¹•x=y:=by rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]
  rw [←he]
  exact Submodule.smul_mem _ _ hxZ

def semiDualFrameTest (p:Fin 2×Fin 2→K):Matrix (Fin 3) (Fin 3) K:=
  semiBinaryLift (Matrix.of fun i j=>p (j,i))

theorem semiDualFrameTest_gamma (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (p:Fin 2×Fin 2→K) (i:I):
    T.gamma (semiDualFrameTest p) i=dotProduct p (semiHalfLeft (T.W i)):=by
  rw [semiDualFrameTest,semiBinary_gamma_pair]
  simp [tracePairLin,dotProduct,Fintype.sum_prod_type,semiHalfLeft,semiBinaryCut_apply,Fin.sum_univ_two,mul_comm,Matrix.of_apply]
  ring

theorem semiDualFrameTest_edges (p:Fin 2×Fin 2→K):
    (semiDualFrameTest p).mulVec (unitVec 2)=0∧Matrix.vecMul (unitVec 2) (semiDualFrameTest p)=0:=by
  constructor <;>funext j <;>fin_cases j <;>simp [semiDualFrameTest,semiBinaryLift,semiBinaryLiftRaw,unitVec,Matrix.mulVec,Matrix.vecMul,dotProduct_single_one,single_dotProduct,Matrix.of_apply]

structure SemiRightGroupFrame
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (v:Fin 3→K) where
  d:ℕ
  hd:1≤d∧d≤3
  C:Fin d→Matrix (Fin 3) (Fin 3) K
  e:Fin d→semiRightGroup T G v
  hC:∀ j,(C j).mulVec (unitVec 2)=0∧Matrix.vecMul (unitVec 2) (C j)=0
  hOff:∀ j i,i∈G→i∉semiRightGroup T G v→(T.V i).mulVec (unitVec 2)=0∨T.gamma (C j) i=0
  hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0
  hHalf:Module.finrank K ((labelSpan (K:=K) T.W (semiRightGroup T G v)).map semiBinaryCut)≤d

open Classical in
theorem SemiHalfGroupFrame.right_group_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit} {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (j0:Fin 3):
    ∃ B:SemiRightGroupFrame T G ((T.V (FR.e j0)).mulVec (unitVec 2)),
      B.d=(Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec (unitVec 2)∈K∙(T.V (FR.e j0)).mulVec (unitVec 2))).card :=by
  classical
  let k:=unitVec (K:=K) 2
  let v:=(T.V (FR.e j0)).mulVec k
  let J:=semiRightGroup T G v
  let B:=Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec k∈K∙v)
  let d:=B.card
  have hB0:j0∈B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,Submodule.mem_span_singleton_self v⟩
  have hd:1≤d∧d≤3:=⟨Finset.card_pos.mpr ⟨j0,hB0⟩,by
    have hh:=Finset.card_le_univ B
    simpa [d] using hh⟩
  let q:B≃Fin d:=Fintype.equivFinOfCardEq (by simp [d])
  let e:Fin d→J:=fun j=>⟨FR.e (q.symm j).val,(mem_semiRightGroup T G v _).mpr ⟨FR.hG _,FR.hV _,(Finset.mem_filter.mp (q.symm j).property).2⟩⟩
  let C:Fin d→Matrix (Fin 3) (Fin 3) K:=fun j=>semiDualFrameTest (FR.p (q.symm j).val)
  refine ⟨⟨d,hd,C,e,fun j=>semiDualFrameTest_edges _,?_,?_,?_⟩,rfl⟩
  · intro j i hi hn
    by_cases hz:(T.V i).mulVec k=0
    · exact Or.inl hz
    · right
      rw [semiDualFrameTest_gamma]
      by_contra hf
      have hh:=FR.hGroup i hi (q.symm j).val hf
      have hB:((T.V (FR.e (q.symm j).val)).mulVec k)∈K∙v:=(Finset.mem_filter.mp (q.symm j).property).2
      have hmem:(T.V i).mulVec k∈K∙v:=((Submodule.span_singleton_le_iff_mem _ _).mpr hB) hh
      exact hn ((mem_semiRightGroup T G v i).mpr ⟨hi,hz,hmem⟩)
  · intro j l
    change T.gamma (semiDualFrameTest (FR.p (q.symm j).val)) (FR.e (q.symm l).val)=_
    rw [semiDualFrameTest_gamma,FR.hp]
    by_cases he:j=l
    · simp [he]
    · have hne:(q.symm j).val≠(q.symm l).val:=fun he'=>he (q.symm.injective (Subtype.ext he'))
      simp [hne,he]
  · let L:=Submodule.span K (Set.range (fun j:B=>semiHalfLeft (T.W (FR.e j.val))))
    have hL:Module.finrank K L≤d:=by
      have hh:=finrank_range_le_card (R:=K) (fun j:B=>semiHalfLeft (T.W (FR.e j.val)))
      rw [Fintype.card_coe] at hh
      exact hh
    let H:=((labelSpan (K:=K) T.W J).map semiBinaryCut).map semiHalfFunction
    have hHL:H≤L:=by
      dsimp [H]
      rw [labelSpan,Submodule.map_span,Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro M ⟨W,⟨X,⟨i,rfl⟩,rfl⟩,rfl⟩
      change semiHalfLeft (T.W i.val)∈L
      have hi:=(mem_semiRightGroup T G v i.val).mp i.property
      rw [FR.hLeft i.val hi.1 hi.2.1]
      apply Submodule.sum_mem
      intro j hj
      by_cases hz:dotProduct (FR.p j) (semiHalfLeft (T.W i.val))=0
      · rw [hz,zero_smul];exact Submodule.zero_mem _
      · have hh:=FR.hGroup i.val hi.1 j hz
        have hn:j∈B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,same_nonzero_ray _ _ _ hi.2.1 (FR.hV j) hh hi.2.2⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hn⟩,rfl⟩)
    have hh:Module.finrank K H≤d:=(Submodule.finrank_mono hHL).trans hL
    change Module.finrank K (((labelSpan (K:=K) T.W J).map semiBinaryCut).map semiHalfFunction)≤d at hh
    rw [←(Submodule.equivMapOfInjective _ semiHalfFunction_injective _).finrank_eq] at hh
    exact hh

#print axioms same_nonzero_ray
#print axioms semiDualFrameTest_gamma
#print axioms semiDualFrameTest_edges
#print axioms SemiHalfGroupFrame.right_group_frame
end M3Atoms
