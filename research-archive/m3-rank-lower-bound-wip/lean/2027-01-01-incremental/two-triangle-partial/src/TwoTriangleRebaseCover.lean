import TwoTriangleMaximality
import TwoTriangleBankSeven

/-! A rebase touching only unknown labels, keeping all three physical
factors in ESeven, preserves the six old station tests. A separate
maximal count bound forces every other actual station to be absent.
This repairs the logical interface for future arbitrary GL2/GL3
rebases; exhaustion is not assumed to be invariant automatically. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
local notation "STape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) TriangleSlots
local notation "RTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 10)

def AtomBound6 :Prop:=∀S:STape,S.BrentExact→atomCount S≤6

theorem ESeven_trace_zero (M:Mat3 K) (hM:M∈ESeven):∀j:Fin 2,Matrix.trace (normalA j*M)=0:=by
  obtain ⟨z,rfl⟩:=hM
  intro j;fin_cases j
  · change Matrix.trace (normalA 0*embedSeven z)=0
    rw [normalA_trace0];simp [embedSeven]
  · change Matrix.trace (normalA 1*embedSeven z)=0
    rw [normalA_trace1];simp [embedSeven]

theorem ESeven_trace_B_zero (M:Mat3 K) (hM:M∈ESeven):∀j:Fin 2,Matrix.trace (normalB j*M)=0:=by
  intro j;exact ESeven_trace_zero M hM (flip2 j)

theorem two_atoms_cover_of_bound (T:STape) (H₀ H₁:Finset TriangleSlots)
    (hne:H₀≠H₁) (h₀:CAtom T H₀) (h₁:CAtom T H₁) (hcap:(cAtoms T).card≤2):
    ∀G,CAtom T G→G=H₀∨G=H₁:=by
  have hsub:({H₀,H₁}:Finset (Finset TriangleSlots))⊆cAtoms T:=by
    intro H hH
    have he:H=H₀∨H=H₁:=by simpa using hH
    rcases he with rfl|rfl
    · exact (mem_cAtoms _ _).mpr h₀
    · exact (mem_cAtoms _ _).mpr h₁
  have hc:({H₀,H₁}:Finset (Finset TriangleSlots)).card=2:=by simp [hne]
  have he:({H₀,H₁}:Finset (Finset TriangleSlots))=cAtoms T:=Finset.eq_of_subset_of_card_le hsub (by omega)
  intro G hG
  have hm:G∈cAtoms T:=(mem_cAtoms _ _).mpr hG
  rw [←he] at hm
  simpa using hm

theorem two_atoms_card_lower (T:STape) (H₀ H₁:Finset TriangleSlots) (hne:H₀≠H₁)
    (h₀:CAtom T H₀) (h₁:CAtom T H₁):2≤(cAtoms T).card:=by
  have hsub:({H₀,H₁}:Finset (Finset TriangleSlots))⊆cAtoms T:=by
    intro H hH
    have he:H=H₀∨H=H₁:=by simpa using hH
    rcases he with rfl|rfl
    · exact (mem_cAtoms _ _).mpr h₀
    · exact (mem_cAtoms _ _).mpr h₁
  simpa [hne] using Finset.card_le_card hsub

namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

theorem replace_support_A (R':RTape) (hU:∀i:Fin 10,R'.U i∈ESeven) (j:Fin 2):
    activeSlice (D.C.extend R').rotate (normalA j)=stationSet (Aidx j):=by
  ext i
  rcases i with i|i
  · rw [←D.A_support j]
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · have he:(D.C.extend R').rotate.gamma (normalA j) (Sum.inr i)=0:=ESeven_trace_zero _ (hU i) j
    simp [activeSlice,he,stationSet_inr]

theorem replace_support_B (R':RTape) (hV:∀i:Fin 10,R'.V i∈ESeven) (j:Fin 2):
    activeSlice (D.C.extend R').rotate.rotate (normalB j)=stationSet (Bidx j):=by
  ext i
  rcases i with i|i
  · rw [←D.B_support j]
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · have he:(D.C.extend R').rotate.rotate.gamma (normalB j) (Sum.inr i)=0:=ESeven_trace_B_zero _ (hV i) j
    simp [activeSlice,he,stationSet_inr]

theorem replace_support_C (R':RTape) (hW:∀i:Fin 10,R'.W i∈ESeven) (j:Fin 2):
    activeSlice (D.C.extend R') (normalC j)=stationSet (Cidx j):=by
  ext i
  rcases i with i|i
  · rw [←D.C_support j]
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  · have he:(D.C.extend R').gamma (normalC j) (Sum.inr i)=0:=ESeven_trace_B_zero _ (hW i) j
    simp [activeSlice,he,stationSet_inr]

end ExactTriangleChart

/-! Any exact normalized chart with the six old literal supports has
exhaustive covers under the transported maximum bound. This also
makes cyclic and transposed symmetry independent of atom-transport
implementation details. -/
noncomputable def chart_of_six_support_bound (hmax:AtomBound6 (K:=K)) (C:RawChart K) (R:RTape)
    (hExact:(C.extend R).BrentExact)
    (ha:∀j:Fin 2,activeSlice (C.extend R).rotate (normalA j)=stationSet (Aidx j))
    (hb:∀j:Fin 2,activeSlice (C.extend R).rotate.rotate (normalB j)=stationSet (Bidx j))
    (hc:∀j:Fin 2,activeSlice (C.extend R) (normalC j)=stationSet (Cidx j)):ExactTriangleChart K:=by
  let S:=C.extend R
  have atomA (j:Fin 2):CAtom S.rotate (stationSet (Aidx j)):=
    ⟨by fin_cases j <;>decide,triColStd j,triRowStd j,triCol_ne j,triRow_ne j,ha j⟩
  have atomB (j:Fin 2):CAtom S.rotate.rotate (stationSet (Bidx j)):=
    ⟨by fin_cases j <;>decide,triColStd (flip2 j),triRowStd (flip2 j),triCol_ne _,triRow_ne _,hb j⟩
  have atomC (j:Fin 2):CAtom S (stationSet (Cidx j)):=
    ⟨by fin_cases j <;>decide,triColStd (flip2 j),triRowStd (flip2 j),triCol_ne _,triRow_ne _,hc j⟩
  have na:stationSet (Aidx 0)≠stationSet (Aidx 1):=by decide
  have nb:stationSet (Bidx 0)≠stationSet (Bidx 1):=by decide
  have nc:stationSet (Cidx 0)≠stationSet (Cidx 1):=by decide
  have hla:=two_atoms_card_lower S.rotate _ _ na (atomA 0) (atomA 1)
  have hlb:=two_atoms_card_lower S.rotate.rotate _ _ nb (atomB 0) (atomB 1)
  have hlc:=two_atoms_card_lower S _ _ nc (atomC 0) (atomC 1)
  have hsum:=hmax S hExact
  unfold atomCount at hsum
  have ca:=two_atoms_cover_of_bound S.rotate _ _ na (atomA 0) (atomA 1) (by omega)
  have cb:=two_atoms_cover_of_bound S.rotate.rotate _ _ nb (atomB 0) (atomB 1) (by omega)
  have cc:=two_atoms_cover_of_bound S _ _ nc (atomC 0) (atomC 1) (by omega)
  refine ⟨C,R,hExact,ha,hb,hc,?_,?_,?_⟩
  · intro G hG;rcases ca G hG with h|h;exact ⟨0,h⟩;exact ⟨1,h⟩
  · intro G hG;rcases cb G hG with h|h;exact ⟨0,h⟩;exact ⟨1,h⟩
  · intro G hG;rcases cc G hG with h|h;exact ⟨0,h⟩;exact ⟨1,h⟩


namespace ExactTriangleChart
variable (D:ExactTriangleChart K)

-- Keep the physical chart and its six known atoms literal.
theorem rebase_chart_cover (hmax:AtomBound6 (K:=K)) (R':RTape) (hExact:(D.C.extend R').BrentExact)
    (hU:∀i:Fin 10,R'.U i∈ESeven) (hV:∀i:Fin 10,R'.V i∈ESeven) (hW:∀i:Fin 10,R'.W i∈ESeven):
    ∃D':ExactTriangleChart K,D'.C=D.C∧D'.R=R':=by
  exact ⟨chart_of_six_support_bound hmax D.C R' hExact
    (D.replace_support_A R' hU) (D.replace_support_B R' hV) (D.replace_support_C R' hW),rfl,rfl⟩

end ExactTriangleChart
#print axioms two_atoms_cover_of_bound
#print axioms chart_of_six_support_bound
#print axioms ExactTriangleChart.rebase_chart_cover
end M3TwoTriangle
