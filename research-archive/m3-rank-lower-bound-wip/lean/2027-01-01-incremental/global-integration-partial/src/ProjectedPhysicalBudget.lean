import GenericProjectedSpanBudget
import ActiveResponseSpace
import PhysicalBound
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Exact two-probe coefficient response budget. Restrict physical
maps to the native normal bank, project along two source-annihilating
linear probes, and count the 9+2e-dimensional native subspace in the
kernel. Matrix transpose gives the identical word-row rank. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

abbrev PhysicalMap (K:Type*) [Field K] := MatThree K→ₗ[K](Fin 3→K)

def physicalTapeSpan (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) :
    Submodule K (PhysicalMap K) := Submodule.span K (Set.range (T.physicalQ eta))

theorem native_eta_in_physicalTapeSpan
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (eta:Fin 3→K) (C:MatThree K) :
    physicalRankMap C eta∈physicalTapeSpan T eta := by
  rw [← h.physicalQ_sum_gamma eta C]
  exact (physicalTapeSpan T eta).sum_mem (fun i _=>(physicalTapeSpan T eta).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))

theorem conductor_native_in_physicalTapeSpan
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (eta:Fin 3→K) (heta:eta≠0)
    (C:MatThree K) (hC:C∈T.physicalE eta) (theta:Fin 3→K) :
    physicalRankMap C theta∈physicalTapeSpan T eta := by
  let L:=physicalTapeSpan T eta
  let F:=L.comap (physicalRankMapLin theta)
  have hle:T.conductorE eta≤F.map T.gammaLin := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,hm,d,hd,rfl⟩
    obtain ⟨u,rfl⟩:=hm
    obtain ⟨C',hrep⟩:=T.exists_conductor_rep eta d hd
    have hmem:physicalRankMap (C' u) theta∈L := by
      rw [← h.physicalQ_sum_conductor eta heta d C' hrep theta u]
      exact L.sum_mem (fun i _=>L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
    exact ⟨C' u,hmem,funext (hrep u)⟩
  obtain ⟨D,hD,he⟩:=hle hC
  exact h.gammaLin_injective he ▸ hD

def physicalProbeMap (N:Submodule K (MatThree K)) {d:Nat}
    (B:Basis (Fin d) K N) (probe:Fin 2→Fin 3→K) :
    PhysicalMap K→ₗ[K](Fin d×Fin 2→K) where
  toFun F x:=dotProduct (probe x.2) (F (B x.1).val)
  map_add' F G:=by funext x;simp [LinearMap.add_apply,dotProduct_add]
  map_smul' c F:=by funext x;simp [LinearMap.smul_apply,dotProduct_smul]

set_option maxHeartbeats 800000 in
theorem projected_physical_budget
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→K) (heta:eta≠0)
    (E:Submodule K (MatThree K)) (hE:E≤T.physicalE eta)
    (N:Submodule K (MatThree K))
    (hN:∀ X∈N,∀ C∈E,tracePairLin C X=0)
    {d:Nat} (B:Basis (Fin d) K N) (probe:Fin 2→Fin 3→K)
    (hProbe:∀ j,dotProduct (probe j) eta=0) :
    let M:Matrix (Fin d×Fin 2) I K:=Matrix.of fun p i=>physicalProbeMap N B probe (T.physicalQ eta i) p
    M.rank+9+2*Module.finrank K E≤Fintype.card I := by
  classical
  let L:=physicalTapeSpan T eta
  let f:=physicalProbeMap N B probe
  let J:=L⊓f.ker
  have hEta:∀ C:MatThree K,physicalRankMap C eta∈J:=by
    intro C
    refine ⟨native_eta_in_physicalTapeSpan T h eta C,?_⟩
    apply LinearMap.mem_ker.mpr
    funext p
    change dotProduct (probe p.2) (tracePairLin C (B p.1).val • eta)=0
    rw [dotProduct_smul,hProbe,smul_zero]
  have hEN:∀ C∈E,∀ theta:Fin 3→K,physicalRankMap C theta∈J:=by
    intro C hC theta
    refine ⟨conductor_native_in_physicalTapeSpan T h eta heta C (hE hC) theta,?_⟩
    apply LinearMap.mem_ker.mpr
    funext p
    change dotProduct (probe p.2) (tracePairLin C (B p.1).val • theta)=0
    rw [hN _ (B p.1).property C hC,zero_smul,dotProduct_zero]
  have hbig:=physical_span_finrank_lower E J eta heta hEta hEN
  simp only [Fintype.card_fin] at hbig
  let M:Matrix (Fin d×Fin 2) I K:=Matrix.of fun p i=>physicalProbeMap N B probe (T.physicalQ eta i) p
  have hr:(f ∘ T.physicalQ eta)=M.col := by
    funext i p
    rfl
  have hb:=projected_span_budget (T.physicalQ eta) f
  rw [hr,Matrix.finrank_span_range_col] at hb
  change M.rank+Module.finrank K J≤Fintype.card I at hb
  change M.rank+9+2*Module.finrank K E≤Fintype.card I
  calc
    _=M.rank+(9+2*Module.finrank K E):=by omega
    _≤M.rank+Module.finrank K J:=Nat.add_le_add_left hbig _
    _≤_:=hb

set_option pp.fullNames true
#print axioms native_eta_in_physicalTapeSpan
#print axioms conductor_native_in_physicalTapeSpan
#print axioms projected_physical_budget
end M3Integration
