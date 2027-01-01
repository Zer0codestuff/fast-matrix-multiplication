import OddNormal
import TapeOperations
import AtomExtensions

/-! Maximality for the odd matching is a genuine antecedent supplied by
the global maximal-tape selection. The bound is transferred to every
exact Fin21 tape by reindexing alone; no maximality of arbitrary
exhaustively numbered tapes is asserted. -/
namespace M3Odd222
open M3Graph M3Foundation M3Native M3Atoms M3Integration
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem reindex_atom_forward666 (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (e:J≃I) (G:Finset I) (h:CAtom T G):CAtom (T.reindex e) (G.map e.symm.toEmbedding):=by
  classical
  obtain ⟨h3,a,r,ha,hr,hG⟩:=h
  refine ⟨by simpa using h3,a,r,ha,hr,?_⟩
  ext j
  rw [←hG]
  constructor
  · intro hj
    have hn:(T.reindex e).gamma (Matrix.vecMulVec a r) j≠0:=(Finset.mem_filter.mp hj).2
    change T.gamma (Matrix.vecMulVec a r) (e j)≠0 at hn
    exact Finset.mem_map.mpr ⟨e j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,by simp⟩
  · intro hj
    obtain ⟨i,hi,hie⟩:=Finset.mem_map.mp hj
    have he:e.symm i=j:=hie
    subst j
    have hn:T.gamma (Matrix.vecMulVec a r) i≠0:=(Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change T.gamma (Matrix.vecMulVec a r) (e (e.symm i))≠0
    simpa using hn

theorem reindex_cAtoms_card_mono666 (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (e:J≃I):(cAtoms T).card≤(cAtoms (T.reindex e)).card:=by
  classical
  let f:Finset I→Finset J:=fun G=>G.map e.symm.toEmbedding
  have hf:Function.Injective f:=by
    intro G H he
    ext i
    have hg:i∈G↔e.symm i∈f G:=by simp [f]
    have hh:i∈H↔e.symm i∈f H:=by simp [f]
    rw [he] at hg
    exact hg.trans hh.symm
  have hsub:(cAtoms T).image f⊆cAtoms (T.reindex e):=by
    intro G hG
    obtain ⟨F,hF,rfl⟩:=Finset.mem_image.mp hG
    exact (mem_cAtoms _ _).mpr (reindex_atom_forward666 T e F ((mem_cAtoms _ _).mp hF))
  have hh:=Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hf] at hh

theorem reindex_atomCount_mono666 (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (e:J≃I):atomCount T≤atomCount (T.reindex e):=by
  have h0:=reindex_cAtoms_card_mono666 T e
  have h1:=reindex_cAtoms_card_mono666 T.rotate e
  have h2:=reindex_cAtoms_card_mono666 T.rotate.rotate e
  change (cAtoms T.rotate).card≤(cAtoms (T.reindex e).rotate).card at h1
  change (cAtoms T.rotate.rotate).card≤(cAtoms (T.reindex e).rotate.rotate).card at h2
  unfold atomCount
  omega

theorem odd_numbering_atomCount_le666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns222):atomCount T≤6:=by
  classical
  let f:Fin 3→Fin 3:=fun a=>⟨N.tau a.val,N.valid a.val a.isLt⟩
  have hfi:Function.Injective f:=fun a b he=>Fin.ext (N.injective a.val b.val a.isLt b.isLt
    (congrArg Fin.val he))
  have hfS:=Finite.injective_iff_surjective.mp hfi
  have hbank (a:Fin 3):(physicalBanks T a.val).card≤2:=by
    obtain ⟨b,hb⟩:=hfS a
    have hτ:N.tau b.val=a.val:=congrArg Fin.val hb
    let G:Finset (Finset I):=(Finset.univ:Finset (Fin 2)).image (fun j=>N.family.supports b.val j.val)
    have hsub:physicalBanks T a.val⊆G:=by
      intro H hH
      rw [←hτ] at hH
      obtain ⟨j,hj,hje⟩:=N.cover b.val b.isLt H hH
      have hj':j<2:=by
        have hh:ns222.size b.val=2:=by fin_cases b <;> decide
        omega
      exact Finset.mem_image.mpr ⟨⟨j,hj'⟩,Finset.mem_univ _,hje⟩
    have hcap:=Finset.card_le_card hsub
    have hG:=Finset.card_image_le (s:=(Finset.univ:Finset (Fin 2))) (f:=fun j=>N.family.supports b.val j.val)
    change G.card≤(Finset.univ:Finset (Fin 2)).card at hG
    simp at hG
    omega
  have h0:=hbank 0
  have h1:=hbank 1
  have h2:=hbank 2
  change (cAtoms T.rotate).card≤2 at h0
  change (cAtoms T.rotate.rotate).card≤2 at h1
  change (cAtoms T).card≤2 at h2
  unfold atomCount
  omega

theorem odd_maximum_bound_fin21_666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (N:PhysicalNumbering T ns222) (h:AtomMaximal T) (h21:Fintype.card I=21):
    ∀S:Tape,S.BrentExact→atomCount S≤6:=by
  classical
  intro S hS
  let e:I≃Fin 21:=Fintype.equivFinOfCardEq h21
  have hh:=h.2 (S.reindex e) (hS.reindex e)
  exact (reindex_atomCount_mono666 S e).trans (hh.trans (odd_numbering_atomCount_le666 N))

#print axioms reindex_atomCount_mono666
#print axioms odd_numbering_atomCount_le666
#print axioms odd_maximum_bound_fin21_666
end M3Odd222
