import TwoTrianglePhysicalChart
import AtomExtensions

/-! Rebase stability comes from the original global maximum over
exact tapes, not merely the chart's current exhaustive atom cover.
Transport the numerical maximum along a literal index equivalence;
no assumption that a new rebase preserves the entire cover. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def supportEmbed (e:J≃I):Finset J↪Finset I:=⟨fun G=>G.map e.toEmbedding,Finset.map_injective e.toEmbedding⟩

theorem cAtoms_reindex_map (T:TTape) (e:J≃I):
    (cAtoms (T.reindex e)).map (supportEmbed e)=cAtoms T:=by
  classical
  ext G
  rw [Finset.mem_map,mem_cAtoms]
  constructor
  · rintro ⟨H,hH,rfl⟩
    obtain ⟨hc,a,r,ha,hr,he⟩:=(mem_cAtoms _ _).mp hH
    refine ⟨by simpa [supportEmbed] using hc,a,r,ha,hr,?_⟩
    change activeSlice T (Matrix.vecMulVec a r)=H.map e.toEmbedding
    rw [←he,activeSlice_reindex_map]
  · intro hG
    obtain ⟨hc,a,r,ha,hr,he⟩:=hG
    let H:=activeSlice (T.reindex e) (Matrix.vecMulVec a r)
    have hmap:H.map e.toEmbedding=G:=by rw [show H=activeSlice (T.reindex e) (Matrix.vecMulVec a r) from rfl,activeSlice_reindex_map,he]
    have hH:H.card=3:=by rw [←Finset.card_map e.toEmbedding,hmap,hc]
    exact ⟨H,(mem_cAtoms _ _).mpr ⟨hH,a,r,ha,hr,rfl⟩,hmap⟩

theorem atomCount_reindex_eq (T:TTape) (e:J≃I):atomCount (T.reindex e)=atomCount T:=by
  have hC:=congrArg Finset.card (cAtoms_reindex_map T e)
  have hA:=congrArg Finset.card (cAtoms_reindex_map T.rotate e)
  have hB:=congrArg Finset.card (cAtoms_reindex_map T.rotate.rotate e)
  simp only [Finset.card_map] at hC hA hB
  unfold atomCount
  change (cAtoms (T.reindex e)).card+(cAtoms (T.rotate.reindex e)).card+(cAtoms (T.rotate.rotate.reindex e)).card=_
  rw [hC,hA,hB]

theorem numbering222_atomCount_le {T:TTape} (N:PhysicalNumbering T ns222):atomCount T≤6:=by
  classical
  let τ:Fin 3→Fin 3:=fun i=>⟨N.tau i.val,N.valid i.val i.isLt⟩
  have hτ:Function.Injective τ:=by
    intro i j he
    apply Fin.ext
    exact N.injective i.val j.val i.isLt j.isLt (congrArg Fin.val he)
  have hs:Function.Surjective τ:=Finite.injective_iff_surjective.mp hτ
  have hb (a:Fin 3):(physicalBanks T a.val).card≤2:=by
    obtain ⟨i,hi⟩:=hs a
    let F:Fin 2→Finset I:=fun j=>N.family.supports i.val j.val
    let L:=Finset.univ.image F
    have he:physicalBanks T a.val⊆L:=by
      intro G hG
      have ha:N.tau i.val=a.val:=congrArg Fin.val hi
      rw [←ha] at hG
      obtain ⟨j,hj,hEq⟩:=N.cover i.val i.isLt G hG
      have hj2:j<2:=by
        have hh:i.val=0∨i.val=1∨i.val=2:=by omega
        rcases hh with hh|hh|hh <;>simpa [hh,ns222,Counts.size] using hj
      exact Finset.mem_image.mpr ⟨⟨j,hj2⟩,Finset.mem_univ _,hEq⟩
    exact (Finset.card_le_card he).trans (by
      change (Finset.univ.image F).card≤2
      exact Finset.card_image_le.trans (by simp))
  have hA:(cAtoms T.rotate).card≤2:=by simpa [physicalBanks] using hb 0
  have hB:(cAtoms T.rotate.rotate).card≤2:=by simpa [physicalBanks] using hb 1
  have hC:(cAtoms T).card≤2:=by simpa [physicalBanks] using hb 2
  unfold atomCount
  omega

-- The exact maximum needed by all later rebases on the chart index set.
theorem maximal222_chart_bound {T:TTape} (N:PhysicalNumbering T ns222) (hm:ExtensionAtomMaximal T)
    (hI:Fintype.card I=21) (S:MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots) (hS:S.BrentExact):atomCount S≤6:=by
  classical
  let e:I≃TriangleSlots:=Fintype.equivOfCardEq (by rw [hI];decide)
  have hh:=hm.toAtomMaximal.2 (S.reindex e) (hS.reindex e)
  rw [atomCount_reindex_eq S e] at hh
  exact hh.trans (numbering222_atomCount_le N)

#print axioms cAtoms_reindex_map
#print axioms atomCount_reindex_eq
#print axioms numbering222_atomCount_le
#print axioms maximal222_chart_bound
end M3TwoTriangle
