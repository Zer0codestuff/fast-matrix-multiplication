import StationPhysicalHankel

/-! Actual one-station conductor chart: the pivot code is two
-dimensional, its cubic product space is four-dimensional, and the
station supplies the independent fifth native test. The station is
either genuinely disjoint or the unique chart infinity direction. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

structure StationCubicChart (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (G:Finset I) (j0:I) (Cstar:MatThree K) where
  d0:I→K
  d1:I→K
  u:Fin 3→Fin 3→K
  A:(Fin 3→K)≃ₗ[K](Fin 3→K)
  C:Fin 4→MatThree K
  r:Fin 6→Fin 3→K
  pairSpan:Submodule.span K {d0,d1}=coordinateKernel (T.conductorD eta) j0
  d1Nonzero:d1≠0
  d0Independent:d0∉K∙d1
  physicalBasis:LinearIndependent K u
  physicalChart:∀ x q,A.symm x q=dotProduct (u q) x
  nativeIndependent:LinearIndependent K C
  nativeFive:Submodule.span K (Set.range C)⊔K∙Cstar=T.physicalE eta
  nativeRows:∀ j q,cubicFirstRow u C j q=r (hankelCubicRowIndex j q)
  zeroCoordinates:∀ i,d0 i=0→d1 i=0→∀ j,T.gamma (C j) i=0
  activeCoordinates:∀ i,d0 i≠0∨d1 i≠0→∃ c:K,c≠0 ∧
    (T.U i).mulVec eta=c • A (binaryQuadratic (d1 i) (d0 i))∧
    ∀ j,T.gamma (C j) i=c*(d1 i)^(3-j.val)*(d0 i)^j.val
  infinity: (∀ i∈G,d0 i=0∧d1 i=0) ∧ (∀ i,d0 i≠0∨d1 i≠0→d1 i≠0) ∨
    (∃ k∈G,d0 k≠0)∧(∀ i∈G,d1 i=0)∧∀ i,d0 i≠0→d1 i=0→i∈G

theorem station_cubic_native_five
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta u0:Fin 3→K) (hn:∀ i,T.maskLin eta u0 i=1)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (j0:I) (hj0:j0∈activeSlice T (Matrix.vecMulVec a r))
    (he:Module.finrank K (T.conductorE eta)=5)
    (C:Fin 4→MatThree K) (hCI:LinearIndependent K C)
    (hCm:∀ j,C j∈T.physicalE eta) (hCj:∀ j,T.gamma (C j) j0=0) :
    Submodule.span K (Set.range C)⊔K∙Matrix.vecMulVec a r=T.physicalE eta := by
  let Cstar:=Matrix.vecMulVec a r
  let S:=Submodule.span K (Set.range C)
  have hS:Module.finrank K S=4:=by rw [show S=Submodule.span K (Set.range C) from rfl,finrank_span_eq_card hCI,Fintype.card_fin]
  have hStar:Cstar∈T.physicalE eta:=by
    change T.gamma Cstar∈T.conductorE eta
    have hw:=actual_word_mem_first_conductor h eta u0 hn a r ha hr (by decide) h3
    have h1:(1:I→K)∈T.maskSpace eta:=⟨u0,funext hn⟩
    change T.gamma Cstar∈productSpan (T.maskSpace eta) (T.conductorD eta)
    rw [←one_mul (T.gamma Cstar)]
    exact mul_mem_productSpan h1 hw
  have hnot:Cstar∉S := by
    intro hmem
    let f:MatThree K→ₗ[K]K:=(LinearMap.proj j0).comp T.gammaLin
    have hle:S≤f.ker:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hCj j)
    exact (Finset.mem_filter.mp hj0).2 (hle hmem)
  have hle:S⊔K∙Cstar≤T.physicalE eta:=sup_le (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hCm j))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hStar)
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [Submodule.finrank_sup_span_singleton hnot,hS,h.finrank_physicalE eta,he]

theorem actual_one_station_cubic_chart
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta) (hplane:EvalPlaneCapacity T eta)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hunique:∀ G:Finset I,CAtom T G→G=activeSlice T (Matrix.vecMulVec a r))
    (hd:Module.finrank K (T.conductorD eta)=3) (he:Module.finrank K (T.conductorE eta)=5)
    (j0:I) (hj0:j0∈activeSlice T (Matrix.vecMulVec a r)) :
    Nonempty (StationCubicChart T eta (activeSlice T (Matrix.vecMulVec a r)) j0 (Matrix.vecMulVec a r)) := by
  let G:=activeSlice T (Matrix.vecMulVec a r)
  let L:=coordinateKernel (T.conductorD eta) j0
  let M:=T.maskSpace eta
  have hM:Module.finrank K M=3:=by rw [show M=T.maskSpace eta from rfl,hm.1.finrank_maskSpace eta heta,Fintype.card_fin]
  have hpoint:=normalized_evalPointCapacity_actual hm.1 hi.le eta u0 hn hdir (pointCapacity_actual_fin3 hm.1 hi.le)
  have hmeet:=plane_word_meets_atom_actual_fin3 hm hi eta u0 heta hn hdir hcol hray
  obtain ⟨hL,hE,hnz⟩:=one_station_critical_pivot_space hm.1 (by decide) (by decide) (by decide) u0 eta heta hn hpoint hplane hmeet
    a r ha hr h3 hunique hd he hM j0 hj0
  change Module.finrank K L=2 at hL
  change Module.finrank K (productSpan M L)=4 at hE
  change ∀ m∈M,∀ d∈L,m≠0→d≠0→m*d≠0 at hnz
  have h1:(1:I→K)∈M:=⟨u0,funext hn⟩
  have hchoice:∃ d0 d1:I→K,d1≠0∧d0∉K∙d1∧Submodule.span K {d0,d1}=L∧
      ((∀ i∈G,d0 i=0∧d1 i=0)∧(∀ i,d0 i≠0∨d1 i≠0→d1 i≠0)∨
       ∃ k∈G,d0 k≠0∧d1 k=0) := by
    by_cases hcoupled:∃ k∈G,∃ d∈L,d k≠0
    · obtain ⟨k,hk,d0,hd0,hk0⟩:=hcoupled
      obtain ⟨d1,hd1,hn0,hspan,hd1k⟩:=pair_basis_of_coordinate_nonzero L hL k d0 hd0 hk0
      exact ⟨d0,d1,hd1,hn0,hspan,Or.inr ⟨k,hk,hk0,hd1k⟩⟩
    · push_neg at hcoupled
      obtain ⟨d0,d1,hd1,hn0,hspan,hinf⟩:=affine_basis_of_two_dimensional_code L hL
      have hd0L:d0∈L:=hspan ▸ Submodule.subset_span (by simp)
      have hd1L:d1∈L:=hspan ▸ Submodule.subset_span (by simp)
      refine ⟨d0,d1,hd1,hn0,hspan,Or.inl ⟨fun i hi=>⟨hcoupled i hi d0 hd0L,hcoupled i hi d1 hd1L⟩,?_⟩⟩
      intro i hi
      exact hinf i (hi.elim (fun h=>⟨d0,hd0L,h⟩) (fun h=>⟨d1,hd1L,h⟩))
  obtain ⟨d0,d1,hd1,hd0,hspan,hcase⟩:=hchoice
  have hd0L:d0∈L:=hspan ▸ Submodule.subset_span (by simp)
  have hd1L:d1∈L:=hspan ▸ Submodule.subset_span (by simp)
  obtain ⟨m0,m1,m2,hMspan,hver⟩:=criticalPair_veronese_coordinates M d0 d1 hd1 hd0 hM h1 (by rwa [hspan]) (by rw [hspan];exact hnz)
  have hChain0(i:I):d0 i*m0.val i+d1 i*m1.val i=0 := by
    by_cases hact:d0 i≠0∨d1 i≠0
    · obtain ⟨c,hc,h0,h1,h2⟩:=hver i hact
      rw [h0,h1];ring
    · push_neg at hact;simp [hact.1,hact.2]
  have hChain1(i:I):d0 i*m1.val i+d1 i*m2.val i=0 := by
    by_cases hact:d0 i≠0∨d1 i≠0
    · obtain ⟨c,hc,h0,h1,h2⟩:=hver i hact
      rw [h1,h2];ring
    · push_neg at hact;simp [hact.1,hact.2]
  obtain ⟨u,A,hU,hu,hA⟩:=mask_chain_physical_chart T hm.1 eta heta m0 m1 m2 hMspan
  obtain ⟨C,R,hCI,hC,hCm,hR⟩:=native_cubic_hankel_from_mask_chain T hm.1 eta heta d0 d1 hd0L.1 hd1L.1
    m0 m1 m2 hMspan hChain0 hChain1 (by rwa [hspan]) u hu
  have hzero(i:I)(h0:d0 i=0)(h1:d1 i=0)(j:Fin 4):T.gamma (C j) i=0 := by
    rw [hC]
    fin_cases j <;> simp [criticalCubicWords,h0,h1]
  have hactive(i:I)(hact:d0 i≠0∨d1 i≠0):∃ c:K,c≠0∧(T.U i).mulVec eta=c • A (binaryQuadratic (d1 i) (d0 i))∧
      ∀ j,T.gamma (C j) i=c*d1 i^(3-j.val)*d0 i^j.val := by
    obtain ⟨c,hc,h0,h1,h2⟩:=hver i hact
    refine ⟨c,hc,?_,?_⟩
    · apply A.symm.injective
      rw [map_smul,A.symm_apply_apply]
      funext j
      rw [hA,←T.maskLin_dot,hu]
      fin_cases j <;> simp [binaryQuadratic,h0,h1,h2] <;> ring
    · intro j
      rw [hC]
      fin_cases j <;> simp [criticalCubicWords,h0,h1,h2] <;> ring
  have hFive:=station_cubic_native_five T hm.1 eta u0 hn a r ha hr h3 j0 hj0 he C hCI hCm (hzero j0 hd0L.2 hd1L.2)
  refine ⟨⟨d0,d1,u,A,C,R,hspan,hd1,hd0,hU,hA,hCI,hFive,hR,hzero,hactive,?_⟩⟩
  rcases hcase with hdis|⟨k,hk,hk0,hk1⟩
  · exact Or.inl hdis
  · have hSame:∀ i∈G,(T.U i).mulVec eta=(T.U k).mulVec eta := by
      intro i hi
      rw [atom_evaluation_eq hm.1 eta u0 hn a r ha hr (by decide) h3 i hi,
          atom_evaluation_eq hm.1 eta u0 hn a r ha hr (by decide) h3 k hk]
    obtain ⟨h0,h1⟩:=station_coupling_infinity_exact T eta u0 hn hpoint G h3 k hk hSame d0 d1 hk0 hk1 m0 m1 m2 hMspan hver
    exact Or.inr ⟨⟨k,hk,hk0⟩,h0,h1⟩

set_option pp.fullNames true
#print axioms station_cubic_native_five
#print axioms actual_one_station_cubic_chart
end M3Integration
