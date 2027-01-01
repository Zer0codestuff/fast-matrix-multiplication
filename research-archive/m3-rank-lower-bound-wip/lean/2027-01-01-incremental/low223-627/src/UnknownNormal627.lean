import TwoPivotNormalization627
import LiteralWeakCaps
/-! Full unknown literal bank rank is the codimension of the exact
supported-test space, with no arbitrary-rank assumption. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

def assigned627:Finset (Fin 21):=Finset.univ.filter (fun i=>i.val<13)
def unknown627:Finset (Fin 21):=Finset.univ\assigned627

theorem mem_unknown627 (i:Fin 21):i∈unknown627↔13≤ i.val:=by
  simp [unknown627,assigned627] <;> omega

theorem known627_card:assigned627.card=13:=by decide
theorem unknown627_card:unknown627.card=8:=by decide

theorem normalTests_eq_testSpace627 (T:Tape730 (K:=K)) (G:Finset (Fin 21)):
    normalTests (labelSpan (K:=K) T.W G)=testSpace T (Finset.univ\G):=by
  classical
  ext C;constructor
  · intro hC i hi
    have hg:i∈G:=by
      by_contra! h
      exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
    exact T.rotate.beta_zero_of_normal _ C hC i
      (Submodule.subset_span ⟨⟨i,hg⟩,rfl⟩)
  · intro hC
    apply (mem_normalTests _ C).mpr
    have hs:labelSpan (K:=K) T.W G≤ LinearMap.ker (traceLinearMap C):=by
      apply Submodule.span_le.mpr
      rintro M ⟨i,rfl⟩
      change T.gamma C i.val=0
      exact hC i.val (by simp [i.property])
    intro V hV
    exact hs hV

theorem unknown_supported_dim627 (T:Tape730 (K:=K)):
    Module.finrank K (testSpace T assigned627)+
      Module.finrank K (labelSpan (K:=K) T.W unknown627)=9:=by
  have hh:=normalTests_finrank (labelSpan (K:=K) T.W unknown627)
  rw [normalTests_eq_testSpace627] at hh
  have he:Finset.univ\unknown627=assigned627:=by decide
  rw [he] at hh
  simpa using hh

theorem two_old_tests627 {T:Tape730 (K:=K)} (X Y:M3Low223.Mat3 (K:=K))
    (hX:activeSlice T X⊆assigned627) (hY:activeSlice T Y⊆assigned627):
    X∈testSpace T assigned627∧Y∈testSpace T assigned627:=by
  constructor
  · intro i hi
    by_contra h
    apply hi;apply hX
    simpa [activeSlice] using h
  · intro i hi
    by_contra h
    apply hi;apply hY
    simpa [activeSlice] using h

#print axioms normalTests_eq_testSpace627
#print axioms unknown_supported_dim627
#print axioms two_old_tests627
end M3Low627
