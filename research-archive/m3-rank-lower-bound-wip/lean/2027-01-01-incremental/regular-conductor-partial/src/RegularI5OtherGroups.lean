import RegularI5SevenIsolation
import RegularI5RightGroupFrame
/-! Once the exact seven-label binary projection is the pure group's
line, every OTHER binary dual selector vanishes on all seven,
including the possible inactive label. Its responding literal group
is then genuinely supported on retained active labels and has at
least four members. Two distinct right directions give disjoint
groups, so native final isolation applies. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem SemiHalfGroupFrame.other_group_minimum
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit} {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (hG:Gᶜ.card=5)
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 2) (T.U i)=0)
    (hExt:∀ i∈G,Matrix.vecMul (unitVec 2) (T.U i)≠0)
    (S:Finset I) (hSG:S⊆G)
    (hIn:∀ i∈G,(T.V i).mulVec (unitVec 2)=0→i∈S)
    (j0 j:Fin 3) (hj:j≠j0)
    (hLine:∀ i∈S,semiHalfLeft (T.W i)∈K∙semiHalfLeft (T.W (FR.e j0))):
    let C:=semiDualFrameTest (FR.p j)
    let L:Finset I:=by classical exact G.filter (fun i=>T.gamma C i≠0)
    L⊆G\S∧4≤L.card∧∀ i∈L,
      (T.V i).mulVec (unitVec 2)≠0∧(T.V i).mulVec (unitVec 2)∈K∙(T.V (FR.e j)).mulVec (unitVec 2):=by
  classical
  let k:=unitVec (K:=K) 2
  let C:=semiDualFrameTest (FR.p j)
  let L:=G.filter (fun i=>T.gamma C i≠0)
  have hLG:L⊆G:=Finset.filter_subset _ _
  have hCZ(i:I)(hi:i∈S):T.gamma C i=0:=by
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hLine i hi)
    change T.gamma (semiDualFrameTest (FR.p j)) i=0
    rw [semiDualFrameTest_gamma,←ht,dotProduct_smul,FR.hp,if_neg hj,smul_zero]
  have hLS:L⊆G\S:=by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hLG hi,fun he=>(Finset.mem_filter.mp hi).2 (hCZ i he)⟩
  have hAll(i:I)(hi:i∈L):(T.V i).mulVec k≠0:=fun he=>(Finset.mem_sdiff.mp (hLS hi)).2 (hIn i (hLG hi) he)
  have hDir(i:I)(hi:i∈L):(T.V i).mulVec k∈K∙(T.V (FR.e j)).mulVec k:=by
    have hh:T.gamma C i≠0:=(Finset.mem_filter.mp hi).2
    exact FR.hGroup i (hLG hi) j (by rwa [semiDualFrameTest_gamma] at hh)
  have he:FR.e j∈L:=by
    apply Finset.mem_filter.mpr
    refine ⟨FR.hG j,?_⟩
    rw [semiDualFrameTest_gamma,FR.hp,if_pos rfl]
    exact one_ne_zero
  let Cs:Fin 1→Matrix (Fin 3) (Fin 3) K:=fun _=>C
  let e:Fin 1→L:=fun _=>⟨FR.e j,he⟩
  have hMin:=I5_right_group_minimum hm hi hAtoms G L hG hLG a s k ((T.V (FR.e j)).mulVec k) ha hs (FR.hV j)
    h3 hsub hV hU hDir hAll hExt 1 (by decide) Cs e (fun _=>semiDualFrameTest_edges _)
    (fun _ i hi' hn=>by by_contra he;exact hn (Finset.mem_filter.mpr ⟨hi',he⟩))
    (fun p q=>by fin_cases p <;>fin_cases q;rw [if_pos rfl];change T.gamma C (FR.e j)=1;rw [semiDualFrameTest_gamma,FR.hp,if_pos rfl])
  exact ⟨hLS,hMin,fun i hi=>⟨hAll i hi,hDir i hi⟩⟩

theorem RegularResponseRows.semi_fzero_final_groups_isolation
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit) {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (hG:Gᶜ.card=5) (hG16:G.card=16)
    (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec (unitVec 2)=0)
    (hU:∀ i∉G,Matrix.vecMul (unitVec 2) (T.U i)=0)
    (hExt:∀ i∈G,Matrix.vecMul (unitVec 2) (T.U i)≠0)
    (S:Finset I) (hS:S.card=7) (hSG:S⊆G)
    (hIn:∀ i∈G,(T.V i).mulVec (unitVec 2)=0→i∈S)
    (j0 j1 j2:Fin 3) (h1:j1≠j0) (h2:j2≠j0)
    (hDist:(T.V (FR.e j2)).mulVec (unitVec 2)∉K∙(T.V (FR.e j1)).mulVec (unitVec 2))
    (h0:FR.e j0∈S)
    (hLine:∀ i∈S,semiHalfLeft (T.W i)∈K∙semiHalfLeft (T.W (FR.e j0)))
    (hW:Module.finrank K (labelSpan (K:=K) T.W S)=5)
    (hPoint:rowOnlyBank (P:=Fin 3) (K∙unitVec 2)≤labelSpan (K:=K) T.W S):False:=by
  classical
  let k:=unitVec (K:=K) 2
  let L:=G.filter (fun i=>T.gamma (semiDualFrameTest (FR.p j1)) i≠0)
  let M:=G.filter (fun i=>T.gamma (semiDualFrameTest (FR.p j2)) i≠0)
  obtain ⟨hL,hL4,hLD⟩:=FR.other_group_minimum hm hi hAtoms hG a s ha hs h3 hsub hV hU hExt S hSG hIn j0 j1 h1 hLine
  obtain ⟨hM,hM4,hMD⟩:=FR.other_group_minimum hm hi hAtoms hG a s ha hs h3 hsub hV hU hExt S hSG hIn j0 j2 h2 hLine
  have hDis:Disjoint L M:=Finset.disjoint_left.mpr fun i hli hmi=>
    hDist (same_nonzero_ray _ _ _ (hLD i hli).1 (FR.hV j2) (hMD i hmi).2 (hLD i hli).2)
  have hBinary:semiHalfLeft (T.W (FR.e j0))≠0:=by
    intro he
    have hh:=FR.hp j0 j0
    rw [he,dotProduct_zero,if_pos rfl] at hh
    exact zero_ne_one hh
  obtain ⟨C,hC,hRow,hCS⟩:=fzero_seven_annihilator_has_special_test T S (FR.e j0) h0 hW hPoint hBinary
  exact I5_seven_native_isolation_impossible h G S L M hG16 hS hSG hL hM hDis hL4 hM4 k
    ((T.V (FR.e j1)).mulVec k) ((T.V (FR.e j2)).mulVec k) (unitVec_nonzero 2)
    hV (fun i hi=>(hLD i hi).2) (fun i hi=>(hMD i hi).2) hExt C hC hRow hCS

#print axioms SemiHalfGroupFrame.other_group_minimum
#print axioms RegularResponseRows.semi_fzero_final_groups_isolation
end M3Atoms
