import OddNormal

/-! Exact cyclic and reflected physical normal charts. The concrete
label permutations retain the same twelve incidence labels and fix
all nine unassigned labels. No tape-existence or gauge assumption is
added to transport an actual normal chart. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Atoms M3PlaneFilter M3Weighted233 M3Low223 M3Integration
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

def oddCycleMap666 : Fin 21→Fin 21 :=
  ![4,2,5,0,3,1,8,9,10,11,6,7,12,13,14,15,16,17,18,19,20]
def oddMirrorMap666 : Fin 21→Fin 21 :=
  ![4,1,5,3,0,2,11,10,9,8,7,6,12,13,14,15,16,17,18,19,20]

private def oddCycleEmbedding666:Fin 21↪Fin 21:=⟨oddCycleMap666,by decide⟩
private def oddMirrorEmbedding666:Fin 21↪Fin 21:=⟨oddMirrorMap666,by decide⟩

noncomputable def oddCyclePerm666:Equiv.Perm (Fin 21):=
  Equiv.ofBijective oddCycleMap666 ⟨by decide,Finite.surjective_of_injective (by decide : Function.Injective oddCycleMap666)⟩
noncomputable def oddMirrorPerm666:Equiv.Perm (Fin 21):=
  Equiv.ofBijective oddMirrorMap666 ⟨by decide,Finite.surjective_of_injective (by decide : Function.Injective oddMirrorMap666)⟩

def flipOld666 (j:Fin 2):Fin 2:=if j=0 then 1 else 0

theorem flipOld_involutive666 (j:Fin 2):flipOld666 (flipOld666 j)=j:=by fin_cases j <;> decide
theorem old_flip666 (j:Fin 2):oldAxis (flipOld666 j)=oppositeAxis j:=by fin_cases j <;> decide
theorem opp_flip666 (j:Fin 2):oppositeAxis (flipOld666 j)=oldAxis j:=by fin_cases j <;> decide

private theorem map_symm_of_map_eq (e:Equiv.Perm (Fin 21)) (A B:Finset (Fin 21))
    (h:A.map e.toEmbedding=B):B.map e.symm.toEmbedding=A:=by
  rw [←h,Finset.map_map]
  simp

theorem cycle_setsA666 (j:Fin 2):(oddSetsB j).map oddCyclePerm666.symm.toEmbedding=oddSetsA j:=by
  apply map_symm_of_map_eq
  change (oddSetsA j).map oddCycleEmbedding666=oddSetsB j
  fin_cases j <;> decide

theorem cycle_setsB666 (j:Fin 2):(oddSetsC j).map oddCyclePerm666.symm.toEmbedding=oddSetsB j:=by
  apply map_symm_of_map_eq
  change (oddSetsB j).map oddCycleEmbedding666=oddSetsC j
  fin_cases j <;> decide

theorem cycle_setsC666 (j:Fin 2):(oddSetsA j).map oddCyclePerm666.symm.toEmbedding=oddSetsC j:=by
  apply map_symm_of_map_eq
  change (oddSetsC j).map oddCycleEmbedding666=oddSetsA j
  fin_cases j <;> decide

theorem mirror_setsA666 (j:Fin 2):(oddSetsC (flipOld666 j)).map oddMirrorPerm666.symm.toEmbedding=oddSetsA j:=by
  apply map_symm_of_map_eq
  change (oddSetsA j).map oddMirrorEmbedding666=oddSetsC (flipOld666 j)
  fin_cases j <;> decide

theorem mirror_setsB666 (j:Fin 2):(oddSetsB (flipOld666 j)).map oddMirrorPerm666.symm.toEmbedding=oddSetsB j:=by
  apply map_symm_of_map_eq
  change (oddSetsB j).map oddMirrorEmbedding666=oddSetsB (flipOld666 j)
  fin_cases j <;> decide

theorem mirror_setsC666 (j:Fin 2):(oddSetsA (flipOld666 j)).map oddMirrorPerm666.symm.toEmbedding=oddSetsC j:=by
  apply map_symm_of_map_eq
  change (oddSetsC j).map oddMirrorEmbedding666=oddSetsA (flipOld666 j)
  fin_cases j <;> decide

theorem reindexCover666 {T:Tape} (e:Equiv.Perm (Fin 21))
    (A B:Fin 2→Finset (Fin 21)) (hAB:∀j,(A j).map e.symm.toEmbedding=B j)
    (hc:∀H,CAtom T H→∃j,A j=H):∀H,CAtom (reindex730 e T) H→∃j,B j=H:=by
  intro H hH
  obtain ⟨L,hL,he⟩:=reindex730_atom_backward e T H hH
  obtain ⟨j,hj⟩:=hc L hL
  exact ⟨j,(hAB j).symm.trans (by rw [hj,←he])⟩

noncomputable def NormalOdd666.cycle (R:NormalOdd666 K):NormalOdd666 K where
  T:=reindex730 oddCyclePerm666 R.T.rotate
  exact:=reindex730_exact R.exact.rotate oddCyclePerm666
  Aeq:=by intro j; change activeSlice (reindex730 oddCyclePerm666 R.T.rotate.rotate) _=_;rw [reindex730_activeSlice,R.Beq,cycle_setsA666]
  Beq:=by intro j; change activeSlice (reindex730 oddCyclePerm666 R.T.rotate.rotate.rotate) _=_;rw [rotate_three,reindex730_activeSlice,R.Ceq,cycle_setsB666]
  Ceq:=by intro j;rw [reindex730_activeSlice,R.Aeq,cycle_setsC666]
  coverA:=by
    change ∀H,CAtom (reindex730 oddCyclePerm666 R.T.rotate.rotate) H→∃j,oddSetsA j=H
    exact reindexCover666 (T:=R.T.rotate.rotate) oddCyclePerm666 oddSetsB oddSetsA cycle_setsA666 R.coverB
  coverB:=by
    change ∀H,CAtom (reindex730 oddCyclePerm666 R.T.rotate.rotate.rotate) H→∃j,oddSetsB j=H
    rw [rotate_three]
    exact reindexCover666 oddCyclePerm666 oddSetsC oddSetsB cycle_setsB666 R.coverC
  coverC:=by
    change ∀H,CAtom (reindex730 oddCyclePerm666 R.T.rotate) H→∃j,oddSetsC j=H
    exact reindexCover666 (T:=R.T.rotate) oddCyclePerm666 oddSetsA oddSetsC cycle_setsC666 R.coverA

private theorem flippedCover666 {T:Tape} (G:Fin 2→Finset (Fin 21))
    (h:∀H,CAtom T H→∃j,G j=H):
    ∀H,CAtom T.reverse.rotate H→∃j,G (flipOld666 j)=H:=by
  intro H hH
  obtain ⟨j,hj⟩:=h H ((CAtom_reverse_rotate_iff T H).mp hH)
  exact ⟨flipOld666 j,by rw [flipOld_involutive666,hj]⟩

private theorem flippedSupport666 (T:Tape) (j:Fin 2):
    activeSlice T.reverse.rotate (Matrix.vecMulVec (basisE (oldAxis j)) (basisE (oppositeAxis j)))=
      activeSlice T (Matrix.vecMulVec (basisE (oldAxis (flipOld666 j))) (basisE (oppositeAxis (flipOld666 j)))):=by
  rw [old_flip666,opp_flip666]
  exact activeSlice_reverse_rotate_outer T _ _

noncomputable def NormalOdd666.mirror (R:NormalOdd666 K):NormalOdd666 K where
  T:=reindex730 oddMirrorPerm666 R.T.reverse
  exact:=reindex730_exact R.exact.reverse oddMirrorPerm666
  Aeq:=by
    intro j
    change activeSlice (reindex730 oddMirrorPerm666 R.T.reverse.rotate) _=_
    rw [reindex730_activeSlice,flippedSupport666,R.Ceq,mirror_setsA666]
  Beq:=by
    intro j
    change activeSlice (reindex730 oddMirrorPerm666 R.T.reverse.rotate.rotate) _=_
    rw [←rotate_rotate_reverse_rotate,reindex730_activeSlice,flippedSupport666,R.Beq,mirror_setsB666]
  Ceq:=by
    intro j
    rw [←rotate_reverse_rotate,reindex730_activeSlice,flippedSupport666,R.Aeq,mirror_setsC666]
  coverA:=by
    change ∀H,CAtom (reindex730 oddMirrorPerm666 R.T.reverse.rotate) H→∃j,oddSetsA j=H
    exact reindexCover666 (T:=R.T.reverse.rotate) oddMirrorPerm666 (fun j=>oddSetsC (flipOld666 j)) oddSetsA mirror_setsA666 (flippedCover666 (T:=R.T) oddSetsC R.coverC)
  coverB:=by
    change ∀H,CAtom (reindex730 oddMirrorPerm666 R.T.reverse.rotate.rotate) H→∃j,oddSetsB j=H
    rw [←rotate_rotate_reverse_rotate]
    exact reindexCover666 oddMirrorPerm666 (fun j=>oddSetsB (flipOld666 j)) oddSetsB mirror_setsB666 (flippedCover666 oddSetsB R.coverB)
  coverC:=by
    change ∀H,CAtom (reindex730 oddMirrorPerm666 R.T.reverse) H→∃j,oddSetsC j=H
    rw [←rotate_reverse_rotate]
    exact reindexCover666 oddMirrorPerm666 (fun j=>oddSetsA (flipOld666 j)) oddSetsC mirror_setsC666 (flippedCover666 oddSetsA R.coverA)

#print axioms NormalOdd666.cycle
#print axioms NormalOdd666.mirror
end M3Odd222
