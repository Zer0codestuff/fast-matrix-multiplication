import CriticalPairVeronese
/-! One station, t=0 critical first conductor: remove one literal atom
coordinate, obtain a genuine zero-free 3×2 critical pair and hence
quadratic Veronese evaluations. Covers coupled as well as disjoint
station words, without any pre-assumed coordinate block. -/
open scoped BigOperators Matrix
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I] [Nonempty Q]

/-- The pivot kernel has exact product dimension four in the one-star
critical t=0 case. -/
theorem one_station_critical_pivot_space
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (u0 : P→K) (qeta : Q→K) (heta : qeta≠0) (hn : ∀ i,T.maskLin qeta u0 i=1)
    (hpt : EvalPointCapacity T qeta) (hpl : EvalPlaneCapacity T qeta) (hmeet : PlaneWordMeetsAtom T qeta)
    (a : P→K) (r : S→K) (ha : a≠0) (hr : r≠0)
    (h3 : (activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hunique : ∀ G : Finset I,CAtom T G→G=activeSlice T (Matrix.vecMulVec a r))
    (hd : Module.finrank K (T.conductorD qeta)=3) (he : Module.finrank K (T.conductorE qeta)=5)
    (hm3 : Module.finrank K (T.maskSpace qeta)=3)
    (j : I) (hj : j∈activeSlice T (Matrix.vecMulVec a r)) :
    let L := coordinateKernel (T.conductorD qeta) j
    Module.finrank K L=2∧Module.finrank K (productSpan (T.maskSpace qeta) L)=4∧
      (∀ m∈T.maskSpace qeta,∀ d∈L,m≠0→d≠0→m*d≠0) := by
  classical
  intro L
  let w := T.gamma (Matrix.vecMulVec a r)
  have hwj : w j≠0 := (Finset.mem_filter.mp hj).2
  have hw : w∈T.conductorD qeta := actual_word_mem_first_conductor h qeta u0 hn a r ha hr hq h3
  have hLdim := coordinateKernel_finrank (T.conductorD qeta) j w hw hwj
  change Module.finrank K (T.conductorD qeta)=Module.finrank K L+1 at hLdim
  have hL : Module.finrank K L=2 := by omega
  have hzero : ∀ m∈T.maskSpace qeta,∀ d∈L,m≠0→d≠0→m*d≠0 := by
    intro m hm d hd hm0 hd0 hprod
    have hdj : d j=0 := hd.2
    have hout : d∉K∙w := by
      intro hin
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hin
      have hh := congrFun hc j
      change c*w j=d j at hh
      rw [hdj] at hh
      have he := (mul_eq_zero.mp hh).resolve_right hwj
      exact hd0 (by rw [← hc,he,zero_smul])
    exact hm0 (full_evalSpan_nozero_product qeta d
      (outside_station_full_evalSpan h hp hq hs qeta heta u0 hn hpt hpl hmeet
        a r ha hr h3 hunique d hd.1 hout) m hm hprod)
  have hMn : T.maskSpace qeta≠⊥ := by intro hz; rw [hz,finrank_bot] at hm3; omega
  have hLn : L≠⊥ := by intro hz; rw [hz,finrank_bot] at hL; omega
  have hlow := productSpan_finrank_hopf (T.maskSpace qeta) L hMn hLn hzero
  have hle : productSpan (T.maskSpace qeta) L≤T.conductorE qeta := productSpan_mono_right' (coordinateKernel_le _ j)
  have hlt : productSpan (T.maskSpace qeta) L<T.conductorE qeta := by
    apply lt_of_le_of_ne hle
    intro heq
    have hOne : (1 : I→K)∈T.maskSpace qeta := ⟨u0,funext hn⟩
    have hwE : w∈T.conductorE qeta := by
      change w∈productSpan (T.maskSpace qeta) (T.conductorD qeta)
      rw [←one_mul w]
      exact mul_mem_productSpan hOne hw
    have hh := productSpan_coordinateKernel_right_le (T.maskSpace qeta) (T.conductorD qeta) j (heq.symm ▸ hwE)
    exact hwj hh
  have hu := Submodule.finrank_lt_finrank_of_lt hlt
  exact ⟨hL,by omega,hzero⟩

/-- Choose a genuine two-word basis of a two-dimensional code. -/
theorem two_word_basis_of_finrank_two (L : Submodule K (I→K)) (hL : Module.finrank K L=2) :
    ∃ d0 d1 : I→K,d1≠0∧d0∉K∙d1∧Submodule.span K {d0,d1}=L := by
  classical
  have hn : L≠⊥ := by intro hz; rw [hz,finrank_bot] at hL; omega
  obtain ⟨d1,hd1,hd1n⟩ := (Submodule.ne_bot_iff _).mp hn
  have hline : K∙d1≤L := (Submodule.span_singleton_le_iff_mem _ _).mpr hd1
  have hnot : ¬L≤K∙d1 := by
    intro he
    have hh := Submodule.finrank_mono he
    rw [hL,finrank_span_singleton hd1n] at hh
    omega
  have hex : ∃ d : I→K,d∈L∧d∉K∙d1 := by
    by_contra hn
    apply hnot
    intro d hd
    by_contra hz
    exact hn ⟨d,hd,hz⟩
  obtain ⟨d0,hd0,hd0n⟩ := hex
  have hsub : K∙d1⊔K∙d0≤L := sup_le hline ((Submodule.span_singleton_le_iff_mem _ _).mpr hd0)
  have hdim : Module.finrank K (show Submodule K (I→K) from K∙d1⊔K∙d0)=2 := by
    rw [Submodule.finrank_sup_span_singleton hd0n,finrank_span_singleton hd1n]
  have he := Submodule.eq_of_le_of_finrank_le hsub (by rw [hL]; exact hdim.ge)
  refine ⟨d0,d1,hd1n,hd0n,?_⟩
  rw [← he,← Submodule.span_union]
  congr 1
  ext i
  simp [or_comm]

/-- Actual critical one-station Veronese code after the pivot. -/
theorem one_station_critical_veronese
    (M D : Submodule K (I→K)) (j : I) (hM : Module.finrank K M=3) (h1 : (1 : I→K)∈M)
    (hL : Module.finrank K (coordinateKernel D j)=2)
    (hE : Module.finrank K (productSpan M (coordinateKernel D j))=4)
    (hnz : ∀ m∈M,∀ d∈coordinateKernel D j,m≠0→d≠0→m*d≠0) :
    ∃ d0 d1 : I→K,Submodule.span K {d0,d1}=coordinateKernel D j∧
      ∃ m0 m1 m2 : M,(K∙m0⊔K∙m1⊔K∙m2=⊤)∧∀ i,d0 i≠0∨d1 i≠0→
        ∃ c : K,c≠0∧m0.val i=c*d1 i^2∧m1.val i= -c*d0 i*d1 i∧m2.val i=c*d0 i^2 := by
  obtain ⟨d0,d1,hd1,hd0,hspan⟩ := two_word_basis_of_finrank_two (coordinateKernel D j) hL
  exact ⟨d0,d1,hspan,criticalPair_veronese_coordinates M d0 d1 hd1 hd0 hM h1 (by rwa [hspan])
    (by rw [hspan]; exact hnz)⟩

#print axioms one_station_critical_pivot_space
#print axioms two_word_basis_of_finrank_two
#print axioms one_station_critical_veronese
end M3Atoms
