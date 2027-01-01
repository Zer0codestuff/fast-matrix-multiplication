import CommonTopSupportRank
import DualMatroidColoops

/-! Zero-surplus basis deletion forces every surviving second factor
inside the native rowplane, hence the unique possible quotient
basis consists of the already-counted exterior labels. Any nonzero
quotient column on another label could extend to a basis, absurd.
This version works on literal finite subsets without compression. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I X:Type*} [Field K] [Fintype I] [DecidableEq I]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

def IsLiteralBasis (u:I→X) (G Z:Finset I):Prop:=
  Z⊆G∧LinearIndependent K (fun i:{i // i∈Z}=>u i.val)∧labelSpan (K:=K) u Z=labelSpan (K:=K) u G

theorem literal_basis_card (u:I→X) (G Z:Finset I) (h:IsLiteralBasis (K:=K) u G Z):
    Z.card=Module.finrank K (labelSpan (K:=K) u G):=by
  classical
  have he:=finrank_span_eq_card h.2.1
  change Module.finrank K (labelSpan (K:=K) u Z)=Fintype.card {i // i∈Z} at he
  rw [h.2.2,Fintype.card_coe] at he
  exact he.symm

theorem literal_basis_exists (u:I→X) (G:Finset I):∃Z,IsLiteralBasis (K:=K) u G Z:=by
  classical
  obtain ⟨Z,hZ,hli,hspan⟩:=M3NoConic.literal_basis_subset (K:=K) u G
  exact ⟨Z,hZ,hli,hspan⟩

theorem literal_basis_contains (u:I→X) (G:Finset I) (i:I) (hi:i∈G) (hu:u i≠0):
    ∃Z,IsLiteralBasis (K:=K) u G Z∧i∈Z:=by
  classical
  have hsing:LinearIndepOn K u ({i}:Set I):=(linearIndepOn_singleton_iff K).mpr hu
  have his:({i}:Set I)⊆(G:Set I):=by simpa using hi
  obtain ⟨B,hBG,hiB,hspan,hli⟩:=exists_linearIndepOn_extension (v:=u) hsing his
  let Z:=B.toFinset
  have hZ:Z⊆G:=fun i hi=>hBG (Set.mem_toFinset.mp hi)
  have he:(Z:Set I)=B:=Set.coe_toFinset B
  have hli':LinearIndependent K (fun i:{i // i∈Z}=>u i.val):=by
    change LinearIndepOn K u (Z:Set I)
    rwa [he]
  have hZspan:labelSpan (K:=K) u Z=labelSpan (K:=K) u G:=by
    have hd:Set.range (fun i:{i // i∈Z}=>u i.val)=u '' (Z:Set I):=by
      ext x;constructor
      · rintro ⟨j,rfl⟩;exact ⟨j,j.property,rfl⟩
      · rintro ⟨j,hj,rfl⟩;exact ⟨⟨j,hj⟩,rfl⟩
    have hg:Set.range (fun i:{i // i∈G}=>u i.val)=u '' (G:Set I):=by
      ext x;constructor
      · rintro ⟨j,rfl⟩;exact ⟨j,j.property,rfl⟩
      · rintro ⟨j,hj,rfl⟩;exact ⟨⟨j,hj⟩,rfl⟩
    unfold labelSpan
    rw [hd,hg,he]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hBG)) (Submodule.span_le.mpr hspan)
  exact ⟨Z,⟨hZ,hli',hZspan⟩,Set.mem_toFinset.mpr (hiB (by simp))⟩

theorem all_basis_contains_class (u:I→X) (G O:Finset I)
    (hO:O⊆G) (hcard:Module.finrank K (labelSpan (K:=K) u G)≤O.card)
    (hAll:∀Z,IsLiteralBasis (K:=K) u G Z→O⊆Z):
    O.card=Module.finrank K (labelSpan (K:=K) u G)∧∀i∈G\O,u i=0:=by
  obtain ⟨Z,hZ⟩:=literal_basis_exists (K:=K) u G
  have hc:=literal_basis_card (K:=K) u G Z hZ
  have hOZ:=hAll Z hZ
  have hle:=Finset.card_le_card hOZ
  have hEq:O.card=Module.finrank K (labelSpan (K:=K) u G):=by omega
  refine ⟨hEq,?_⟩
  intro i hi
  by_contra hn
  obtain ⟨B,hB,hiB⟩:=literal_basis_contains (K:=K) u G i (Finset.mem_sdiff.mp hi).1 hn
  have hOB:=hAll B hB
  have hbc:=literal_basis_card (K:=K) u G B hB
  have he:O=B:=Finset.eq_of_subset_of_card_le hOB (by omega)
  exact (Finset.mem_sdiff.mp hi).2 (he.symm ▸ hiB)

#print axioms literal_basis_exists
#print axioms literal_basis_contains
#print axioms all_basis_contains_class
end M3TwoTriangle
