import FoundationIntegration
import AtomPairAxes
import SetFamily
open scoped BigOperators Matrix
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem intersect_nonempty_iff_not_disjoint (G H:Finset I): (G∩H).Nonempty↔¬Disjoint G H:=by
  constructor
  · intro hn hd
    obtain ⟨x,hx⟩:=hn
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  · intro hn
    by_contra he
    apply hn
    apply Finset.disjoint_left.mpr
    intro x hG hH
    exact he ⟨x,Finset.mem_inter.mpr ⟨hG,hH⟩⟩

theorem atomTriangle_sets {T:Tape} (h:T.BrentExact) {G H J:Finset I}
    (hG:CAtom T.rotate G) (hH:CAtom T.rotate.rotate H) (hJ:CAtom T J)
    (gh:(G∩H).Nonempty) (gj:(G∩J).Nonempty) (hj:(H∩J).Nonempty):∃x,x∈G∧x∈H∧x∈J:=by
  obtain ⟨g3,q,p,hq,hp,eg⟩:=hG
  obtain ⟨h3,t,b,ht,hb,eh⟩:=hH
  obtain ⟨j3,a,r,ha,hr,ej⟩:=hJ
  have h1:dotProduct b q≠0:=by
    intro hz
    have hd:Disjoint H G:=by
      rw [←eh,←eg]
      exact (opposite_pairing_zero_iff_disjoint (T:=T.rotate) h.rotate t b q p ht hq hp (by simp) (eg.symm ▸ g3)).mp hz
    exact (intersect_nonempty_iff_not_disjoint G H).mp gh hd.symm
  have h2:dotProduct p a≠0:=by
    intro hz
    have hd:Disjoint G J:=by
      rw [←eg,←ej]
      exact (opposite_pairing_zero_iff_disjoint h q p a r hq ha hr (by simp) (ej.symm ▸ j3)).mp hz
    exact (intersect_nonempty_iff_not_disjoint G J).mp gj hd
  have h3':dotProduct r t≠0:=by
    intro hz
    have hd:Disjoint J H:=by
      rw [←ej,←eh]
      have hh:=(opposite_pairing_zero_iff_disjoint (T:=T.rotate.rotate) h.rotate.rotate a r t b ha ht hb (by simp) (eh.symm ▸ h3)).mp hz
      simpa only [rotate_three] using hh
    exact (intersect_nonempty_iff_not_disjoint H J).mp hj hd.symm
  obtain ⟨x,hx,hy,hz⟩:=nonzero_pairings_triangle h q p a t r b h1 h2 h3'
  exact ⟨x,eg ▸ hx,eh ▸ hy,ej ▸ hz⟩

theorem twoMiss_sets {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    {G G' H H':Finset I} (hG:CAtom T.rotate G) (hG':CAtom T.rotate G')
    (hH:CAtom T H) (hH':CAtom T H') (hn:H≠H') (hh1:Disjoint G H) (hh2:Disjoint G H')
    (hh3:Disjoint G' H) (hh4:Disjoint G' H'):G=G':=by
  classical
  obtain ⟨g3,q,p,hq,hp,eg⟩:=hG
  obtain ⟨g3',q',p',hq',hp',eg'⟩:=hG'
  obtain ⟨h3,a,r,ha,hr,eh⟩:=hH
  obtain ⟨h3',a',r',ha',hr',eh'⟩:=hH'
  let A:Fin 2→Fin 3→K:=![a,a']
  let R:Fin 2→Fin 3→K:=![r,r']
  let J:Fin 2→Finset I:=![H,H']
  have hJinj:Function.Injective J:=by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [J]
  have hAz:∀j,A j≠0:=by intro j; fin_cases j <;> assumption
  have hRz:∀j,R j≠0:=by intro j; fin_cases j <;> assumption
  have hJ3:∀j,(J j).card=3:=by intro j; fin_cases j <;> assumption
  have hJ:∀j,activeSlice T (Matrix.vecMulVec (A j) (R j))=J j:=by
    intro j; fin_cases j <;> assumption
  have hli:=two_atom_columns_independent h (by simp) (strong_pointCapacity h.1 (by simp) (by simp) (by simp) hI) J hJinj A R hAz hRz hJ3 hJ
  have hm:∀j,Disjoint (activeSlice T.rotate (Matrix.vecMulVec q p)) (activeSlice T (Matrix.vecMulVec (A j) (R j))):=by
    intro j; rw [eg,hJ j]; fin_cases j <;> assumption
  have hm':∀j,Disjoint (activeSlice T.rotate (Matrix.vecMulVec q' p')) (activeSlice T (Matrix.vecMulVec (A j) (R j))):=by
    intro j; rw [eg',hJ j]; fin_cases j <;> assumption
  have hnd:=two_miss_actual_atoms_not_disjoint h.1 (by simp) (by simp) q q' p p' hq hq' hp hp'
    (eg.symm ▸ g3) (eg'.symm ▸ g3') A R hli hRz hm hm'
    (strong_pointCapacity h.1.rotate.reverse.rotate (by simp) (by simp) (by simp) hI)
  rw [eg,eg'] at hnd
  by_contra hne
  exact hnd (distinct_atoms_disjoint (minimal_rotate h) (by simp)
    (strong_pointCapacity h.1.rotate (by simp) (by simp) (by simp) hI)
    ⟨g3,q,p,hq,hp,eg⟩ ⟨g3',q',p',hq',hp',eg'⟩ hne)

/-- Put the common neighbor first, then the two missed neighbors. -/
theorem three_neighbors_frame (S Q:Finset (Finset I)) (hS:S.card=3) (hQ:Q.card=1) (hsub:Q⊆S):
    ∃ C:Fin 3→Finset I,Function.Injective C ∧ (∀j,C j∈S) ∧ (∀j,j≠0→C j∉Q) := by
  obtain ⟨J,hJ⟩:=Finset.card_eq_one.mp hQ
  have hmem:J∈S:=hsub (by simp [hJ])
  have h2:(S.erase J).card=2:=by rw [Finset.card_erase_of_mem hmem,hS]
  obtain ⟨X,Y,hXY,hXYeq⟩:=Finset.card_eq_two.mp h2
  have hx:X∈S.erase J:=by simp [hXYeq]
  have hy:Y∈S.erase J:=by simp [hXYeq]
  obtain ⟨hxj,hxs⟩:=Finset.mem_erase.mp hx
  obtain ⟨hyj,hys⟩:=Finset.mem_erase.mp hy
  let C:Fin 3→Finset I:=![J,X,Y]
  refine ⟨C,?_,?_,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [C,eq_comm]
  · intro j; fin_cases j <;> assumption
  · intro j hn; fin_cases j <;> simp_all [C,hJ]

theorem fullForce_sets {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    {G H:Finset I} (hG:CAtom T.rotate G) (hH:CAtom T.rotate.rotate H)
    (hc:((cAtoms T).filter (fun J=>(G∩J).Nonempty∧(H∩J).Nonempty)).card=1)
    (hf:((cAtoms T).filter (fun J=>(G∩J).Nonempty)).card=3):(G∩H).Nonempty:=by
  classical
  let S:Finset (Finset I):=(cAtoms T).filter (fun J=>(G∩J).Nonempty)
  let Q:Finset (Finset I):=(cAtoms T).filter (fun J=>(G∩J).Nonempty∧(H∩J).Nonempty)
  have hsub:Q⊆S:=by intro J hJ; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJ).1,(Finset.mem_filter.mp hJ).2.1⟩
  obtain ⟨C,hCinj,hC,hmiss⟩:=three_neighbors_frame S Q hf hc hsub
  have hCatom:∀j,CAtom T (C j):=fun j=>(mem_cAtoms T _).mp ((Finset.mem_filter.mp (hC j)).1)
  have hsC:∀j,∃a r:Fin 3→K,a≠0∧r≠0∧activeSlice T (Matrix.vecMulVec a r)=C j:=fun j=>(hCatom j).2
  choose a r ha hr he using hsC
  have labExists:∀j,∃x,x∈G∧x∈C j:=by
    intro j; have hh:=(Finset.mem_filter.mp (hC j)).2
    simpa [Finset.Nonempty,Finset.mem_inter] using hh
  choose lab hlG hlC using labExists
  have hlinj:Function.Injective lab:=by
    intro i j hij
    by_contra hn
    have hd:=distinct_atoms_disjoint h (by simp) (strong_pointCapacity h.1 (by simp) (by simp) (by simp) hI)
      (hCatom i) (hCatom j) (fun hh=>hn (hCinj hh))
    exact Finset.disjoint_left.mp hd (hlC i) (hij.symm ▸ hlC j)
  obtain ⟨g3,q,p,hq,hp,eg⟩:=hG
  obtain ⟨h3,t,b,ht,hb,eh⟩:=hH
  have hmiss':∀j:Fin 3,j≠0→Disjoint (activeSlice T.rotate.rotate (Matrix.vecMulVec t b))
      (activeSlice T (Matrix.vecMulVec (a j) (r j))) := by
    intro j hn
    rw [eh,he j]
    by_contra hnd
    apply hmiss j hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hC j)).1,(Finset.mem_filter.mp (hC j)).2,
      (intersect_nonempty_iff_not_disjoint H (C j)).mpr hnd⟩
  have hl:=full_cNeighbors_forces_AB h.1 (by simp) (by simp) (by simp) q p hq hp (eg.symm ▸ g3)
    t b ht hb (eh.symm ▸ h3) a r ha hr (fun j=>(he j).symm ▸ (hCatom j).1) lab hlinj
    (fun j=>(eg.symm ▸ hlG j)) (fun j=>(he j).symm ▸ hlC j) hmiss'
    (strong_pointCapacity h.1.rotate.rotate (by simp) (by simp) (by simp) hI)
  exact ⟨lab 0,Finset.mem_inter.mpr ⟨hlG 0,eh ▸ hl⟩⟩

end M3Graph
