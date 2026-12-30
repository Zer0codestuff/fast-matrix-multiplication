import PhysicalDimension
import TwoConductors
/-! The actual physical-bound inequality for an arbitrary exact tape and
nonzero eta. No rectangular rank or later capacity assumption. -/
open scoped BigOperators
namespace M3Conductor
variable {K I : Type*} [Field K] [Fintype I]

def productSpan (M N : Submodule K (I → K)) : Submodule K (I → K) :=
  Submodule.span K {w | ∃ m ∈ M, ∃ n ∈ N, w = m*n}

theorem mul_mem_productSpan {M N : Submodule K (I → K)} {m n : I → K}
    (hm : m ∈ M) (hn : n ∈ N) : m*n ∈ productSpan M N :=
  Submodule.subset_span ⟨m,hm,n,hn,rfl⟩

theorem productSpan_conductor_le (M N : Submodule K (I → K)) :
    productSpan M (conductor N M) ≤ N := by
  apply Submodule.span_le.mpr
  rintro w ⟨m,hm,d,hd,rfl⟩
  exact hd m hm

end M3Conductor

namespace M3Foundation
open M3Conductor
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def MatrixTape.maskSpace (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (I → K) := (T.maskLin eta).range

def MatrixTape.testCode (T : MatrixTape K P Q S I) :
    Submodule K (I → K) := T.gammaLin.range

def MatrixTape.conductorD (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (I → K) := conductor T.testCode (T.maskSpace eta)

def MatrixTape.conductorE (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (I → K) := productSpan (T.maskSpace eta) (T.conductorD eta)

def MatrixTape.physicalE (T : MatrixTape K P Q S I) (eta : Q → K) :
    Submodule K (Matrix P S K) := (T.conductorE eta).comap T.gammaLin

theorem MatrixTape.conductorE_le_testCode (T : MatrixTape K P Q S I) (eta : Q → K) :
    T.conductorE eta ≤ T.testCode :=
  productSpan_conductor_le (T.maskSpace eta) T.testCode

/-- Representatives of one conductor word exist for every physical row. -/
theorem MatrixTape.exists_conductor_rep (T : MatrixTape K P Q S I)
    (eta : Q → K) (d : I → K) (hd : d ∈ T.conductorD eta) :
    ∃ C : (P → K) → Matrix P S K,
      ∀ u i, T.gamma (C u) i = T.maskLin eta u i * d i := by
  classical
  have he (u : P → K) :
      T.maskLin eta u * d ∈ T.gammaLin.range :=
    hd (T.maskLin eta u) ⟨u,rfl⟩
  choose C hC using he
  exact ⟨C,fun u i => congrFun (hC u) i⟩

/-- The physical test subspace has exactly the coordinate-code dimension. -/
theorem MatrixTape.BrentExact.finrank_physicalE [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q → K) :
    Module.finrank K (T.physicalE eta) = Module.finrank K (T.conductorE eta) := by
  have hm := (Submodule.equivMapOfInjective T.gammaLin h.gammaLin_injective
    (T.physicalE eta)).finrank_eq
  have he : (T.physicalE eta).map T.gammaLin = T.conductorE eta :=
    Submodule.map_comap_eq_self (T.conductorE_le_testCode eta)
  rw [he] at hm
  exact hm

/-- Actual physical-bound inequality of the normalized conductor method.
Only eta≠0 and tape exactness are needed for this part. -/
theorem MatrixTape.BrentExact.physical_bound [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (eta : Q → K) (heta : eta ≠ 0) :
    Fintype.card P * Fintype.card S + (Fintype.card Q - 1) *
      Module.finrank K (T.conductorE eta) ≤ Fintype.card I := by
  classical
  let L : Submodule K (Matrix S P K →ₗ[K] (Q → K)) :=
    Submodule.span K (Set.range (T.physicalQ eta))
  have hEta : ∀ C, physicalRankMap C eta ∈ L := by
    intro C
    rw [← h.physicalQ_sum_gamma eta C]
    exact L.sum_mem (fun i hi => L.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩))
  have hE : ∀ C ∈ T.physicalE eta, ∀ theta, physicalRankMap C theta ∈ L := by
    intro C hC theta
    let F := L.comap (physicalRankMapLin theta)
    have hle : T.conductorE eta ≤ F.map T.gammaLin := by
      apply Submodule.span_le.mpr
      rintro w ⟨m,hm,d,hd,rfl⟩
      obtain ⟨u,rfl⟩ := hm
      obtain ⟨C',hrep⟩ := T.exists_conductor_rep eta d hd
      have hmem : physicalRankMap (C' u) theta ∈ L := by
        rw [← h.physicalQ_sum_conductor eta heta d C' hrep theta u]
        exact L.sum_mem (fun i hi => L.smul_mem _
          (Submodule.subset_span ⟨i,rfl⟩))
      refine ⟨C' u,hmem,?_⟩
      funext i
      exact hrep u i
    have hw := hle hC
    obtain ⟨C',hm,he⟩ := hw
    have he' : C' = C := h.gammaLin_injective he
    subst C'
    exact hm
  have hdim := physical_span_finrank_lower (T.physicalE eta) L eta heta hEta hE
  rw [h.finrank_physicalE eta] at hdim
  have hL : Module.finrank K L ≤ Fintype.card I :=
    finrank_range_le_card (T.physicalQ eta)
  exact le_trans hdim hL

#print axioms productSpan_conductor_le
#print axioms MatrixTape.exists_conductor_rep
#print axioms MatrixTape.BrentExact.finrank_physicalE
#print axioms MatrixTape.BrentExact.physical_bound
end M3Foundation
