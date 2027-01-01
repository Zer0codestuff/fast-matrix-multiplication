import CommonTopZeroSurplusTerminal
import DualMatroidClassTerminal

/-! Lift a literal finite support to its subtype for relation-code
rank calculations, and return exact subspaces to the original
labels. No repeated labels or dimension changes are introduced. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def slotEmbedding (G:Finset I):{i // i∈G}↪I:=⟨Subtype.val,Subtype.val_injective⟩

-- Use ordinary Finset I via the canonical subtype-value embedding.
theorem slot_map_univ (G:Finset I):(Finset.univ:Finset {i // i∈G}).map (slotEmbedding G)=G:=by
  classical
  ext i;rw [Finset.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩;exact j.property
  · intro hi;exact ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

theorem slot_map_sub (G:Finset I) (J:Finset {i // i∈G}):J.map (slotEmbedding G)⊆G:=by
  classical
  intro i hi;obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi;exact j.property

theorem slot_map_erase (G:Finset I) (i:{i // i∈G}):
    ((Finset.univ:Finset {i // i∈G})\{i}).map (slotEmbedding G)=G.erase i.val:=by
  classical
  ext j;rw [Finset.mem_map,Finset.mem_erase]
  constructor
  · rintro ⟨k,hk,rfl⟩
    refine ⟨?_,k.property⟩
    intro he
    have hk':k=i:=Subtype.ext he
    exact (Finset.mem_sdiff.mp hk).2 (by simp [hk'])
  · rintro ⟨hji,hj⟩
    refine ⟨⟨j,hj⟩,?_,rfl⟩
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact fun he=>hji (congrArg Subtype.val he)

theorem labelSpan_slot_map (u:I→X) (G:Finset I) (J:Finset {i // i∈G}):
    labelSpan (K:=K) u (J.map (slotEmbedding G))=
      labelSpan (K:=K) (fun i:{i // i∈G}=>u i.val) J:=by
  unfold labelSpan
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,hj,he⟩:=Finset.mem_map.mp i.property
    exact ⟨⟨j,hj⟩,congrArg u he⟩
  · rintro ⟨j,rfl⟩
    exact ⟨⟨j.val.val,Finset.mem_map.mpr ⟨j.val,j.property,rfl⟩⟩,rfl⟩

theorem labelSpan_slot_top (u:I→X) (G:Finset I):
    Submodule.span K (Set.range (fun i:{i // i∈G}=>u i.val))=labelSpan (K:=K) u G:=rfl

theorem labelSpan_erase_rank_drop (u:I→X) (G:Finset I) (j:{i // i∈G})
    (h:coeffEval (K:=K) (fun i:{i // i∈G}=>u i.val) j=0):
    Module.finrank K (labelSpan (K:=K) u (G.erase j.val))<Module.finrank K (labelSpan (K:=K) u G):=by
  classical
  let v:{i // i∈G}→X:=fun i=>u i.val
  have hzero:kerRestrict (K:=K) v {j}=0:=by
    apply LinearMap.ext
    intro x
    funext i
    have hij:i.val=j:=Finset.mem_singleton.mp i.property
    change coeffEval (K:=K) v i.val x=0
    rw [hij,h] <;>rfl
  have he:=kerRestrict_rank_formula (K:=K) v {j}
  rw [hzero,LinearMap.range_zero,finrank_bot,zero_add,Finset.card_singleton] at he
  have hcomp:complementSpan (K:=K) v {j}=labelSpan (K:=K) u (G.erase j.val):=by
    change labelSpan (K:=K) v (Finset.univ\{j})=_
    rw [←labelSpan_slot_map (K:=K) u G (Finset.univ\{j}),slot_map_erase]
  rw [hcomp] at he
  change Module.finrank K (labelSpan (K:=K) u G)=_ at he
  omega

#print axioms slot_map_erase
#print axioms labelSpan_slot_map
#print axioms labelSpan_erase_rank_drop
end M3TwoTriangle
