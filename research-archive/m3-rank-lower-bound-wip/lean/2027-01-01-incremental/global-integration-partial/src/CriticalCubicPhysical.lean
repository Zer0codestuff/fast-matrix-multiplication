import CriticalPairCubic
import OneStationCriticalPair
import PhysicalBound
/-! Lift the exact cubic coefficient basis through the literal native
gamma map. The physical matrices are independent by coefficient
independence, not by a genericity assumption. -/
open scoped BigOperators Matrix
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

/-- Independent coefficient words in the native test code lift to
independent physical tests. -/
theorem independent_native_test_lifts {J : Type*} [Fintype J]
    (T : MatrixTape K P Q S I) (b : J→I→K) (hLI : LinearIndependent K b)
    (hb : ∀ j,b j∈T.testCode) :
    ∃ C : J→Matrix P S K,LinearIndependent K C∧∀ j,T.gamma (C j)=b j := by
  have hex (j : J) : ∃ C : Matrix P S K,T.gamma C=b j := hb j
  choose C hC using hex
  refine ⟨C,?_,hC⟩
  rw [Fintype.linearIndependent_iff] at hLI ⊢
  intro x hx j
  have hh := congrArg T.gammaLin hx
  simp only [map_sum,map_smul,map_zero,MatrixTape.gammaLin_apply,hC] at hh
  exact hLI x hh j

/-- The actual critical first-conductor pair supplies a physical cubic
pencil with the same four independent native coefficient words. -/
theorem critical_conductor_cubic_native_tests
    (T : MatrixTape K P Q S I) (eta : Q→K) (d0 d1 : I→K)
    (hd0D : d0∈T.conductorD eta) (hd1D : d1∈T.conductorD eta)
    (hd1 : d1≠0) (hd0 : d0∉K∙d1) (hM : Module.finrank K (T.maskSpace eta)=3)
    (h1 : (1 : I→K)∈T.maskSpace eta)
    (hE : Module.finrank K (productSpan (T.maskSpace eta) (Submodule.span K {d0,d1}))=4)
    (hnz : ∀ m∈T.maskSpace eta,∀ d∈Submodule.span K {d0,d1},m≠0→d≠0→m*d≠0) :
    ∃ C : Fin 4→Matrix P S K,LinearIndependent K C∧
      (∀ i,d0 i=0∧d1 i=0→∀ j,T.gamma (C j) i=0)∧
      ∀ i,d0 i≠0∨d1 i≠0→∃ c : K,c≠0∧∀ j,T.gamma (C j) i=c*(d1 i)^(3-j.val)*(d0 i)^j.val := by
  obtain ⟨b,hb,hspan,hzero,hactive⟩ := criticalPair_cubic_coordinates (T.maskSpace eta) d0 d1 hd1 hd0 hM h1 hE hnz
  have hD : Submodule.span K {d0,d1}≤T.conductorD eta := by
    apply Submodule.span_le.mpr
    intro d hd
    rcases Set.mem_insert_iff.mp hd with rfl|hd
    · exact hd0D
    · have he := Set.mem_singleton_iff.mp hd
      exact he ▸ hd1D
  have hsub : productSpan (T.maskSpace eta) (Submodule.span K {d0,d1})≤T.testCode :=
    (productSpan_mono_right' hD).trans (T.conductorE_le_testCode eta)
  obtain ⟨C,hC,hγ⟩ := independent_native_test_lifts T b hb (fun j => hsub (hspan ▸ Submodule.subset_span ⟨j,rfl⟩))
  refine ⟨C,hC,?_,?_⟩
  · intro i hi j
    rw [hγ]
    exact hzero i hi j
  · intro i hi
    obtain ⟨c,hc,he⟩ := hactive i hi
    exact ⟨c,hc,fun j => by rw [hγ]; exact he j⟩

#print axioms independent_native_test_lifts
#print axioms critical_conductor_cubic_native_tests
end M3Atoms
