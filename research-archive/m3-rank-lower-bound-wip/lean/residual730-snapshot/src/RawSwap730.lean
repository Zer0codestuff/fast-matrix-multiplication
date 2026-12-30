import RawGeometry730
/-! Rename the two equal C2-only incidence labels. This changes neither
station support sets nor exactness, and does not rebase distinct terms. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

def swap730 : Equiv.Perm (Fin 21):=Equiv.swap 11 12

theorem swap730_Asets (j:Fin 2):(setsA730 j).map swap730.symm.toEmbedding=setsA730 j:=by
  fin_cases j <;> decide
theorem swap730_Bsets (j:Fin 2):(setsB730 j).map swap730.symm.toEmbedding=setsB730 j:=by
  fin_cases j <;> decide
theorem swap730_Csets (j:Fin 3):(setsC730 j).map swap730.symm.toEmbedding=setsC730 j:=by
  fin_cases j <;> decide

def swapStationAxes730 {n:Nat} {T:Tape730 (K:=K)} {G:Fin n→Finset (Fin 21)}
    (D:StationAxes n T G) (hG:∀j,(G j).map swap730.symm.toEmbedding=G j):
    StationAxes n (reindex730 swap730 T) G where
  col:=D.col
  row:=D.row
  colNZ:=D.colNZ
  rowNZ:=D.rowNZ
  support:=by
    intro j
    rw [reindex730_activeSlice,D.support,hG]

theorem swapCover730 {n:Nat} {T:Tape730 (K:=K)} {G:Fin n→Finset (Fin 21)}
    (hG:∀j,(G j).map swap730.symm.toEmbedding=G j)
    (hc:∀H,CAtom T H→∃j,G j=H):
    ∀H,CAtom (reindex730 swap730 T) H→∃j,G j=H:=by
  intro H hH
  obtain ⟨J,hJ,hje⟩:=reindex730_atom_backward swap730 T H hH
  obtain ⟨j,hj⟩:=hc J hJ
  exact ⟨j,(hG j).symm.trans (by rw [hj,←hje])⟩

noncomputable def Raw730.swap (R:Raw730 K):Raw730 K where
  T:=reindex730 swap730 R.T
  exact:=reindex730_exact R.exact swap730
  A:=swapStationAxes730 R.A swap730_Asets
  B:=swapStationAxes730 R.B swap730_Bsets
  C:=swapStationAxes730 R.C swap730_Csets
  coverA:=by
    change ∀H,CAtom (reindex730 swap730 R.T.rotate) H→∃j,setsA730 j=H
    exact swapCover730 (T:=R.T.rotate) swap730_Asets R.coverA
  coverB:=by
    change ∀H,CAtom (reindex730 swap730 R.T.rotate.rotate) H→∃j,setsB730 j=H
    exact swapCover730 (T:=R.T.rotate.rotate) swap730_Bsets R.coverB
  coverC:=swapCover730 (T:=R.T) swap730_Csets R.coverC

theorem Raw730.swap_V11 (R:Raw730 K):R.swap.T.V 11=R.T.V 12:=by rfl
theorem Raw730.swap_V12 (R:Raw730 K):R.swap.T.V 12=R.T.V 11:=by rfl

#print axioms swap730_Asets
#print axioms swap730_Bsets
#print axioms swap730_Csets
#print axioms swapCover730
#print axioms Raw730.swap_V11
#print axioms Raw730.swap_V12
end M3Low223
