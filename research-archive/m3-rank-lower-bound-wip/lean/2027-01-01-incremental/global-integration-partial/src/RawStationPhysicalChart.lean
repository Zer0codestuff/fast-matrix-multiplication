import OneStationPhysicalChart
import RawStationPhysicalHankel

/-! Exact field-polymorphic variant of the corresponding previously audited cubic-source body. -/
noncomputable section
namespace M3Integration.RawStation
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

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


set_option pp.fullNames true
#print axioms station_cubic_native_five
end M3Integration.RawStation
