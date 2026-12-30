import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
/-! Mixed-slot dual-X projection for the 730 residual chart. The cancellation
identities are explicit hypotheses of this local algebra lemma; the native
slice / selector derivation is a separate step. -/
open scoped Matrix
namespace M3Low223
variable {K : Type*} [Field K]

abbrev M23 := Matrix (Fin 2) (Fin 3) K

def proj730 (d : K) (V : Matrix (Fin 3) (Fin 3) K) : M23 (K:=K) :=
  fun i j => if i=0 then V j 0 else V j 1-d*V j 2

def p9 (d : K) : M23 (K:=K) := !![0,0,1;0,0,1-d]
def p10 (b : K) : M23 (K:=K) := !![0,0,0;0,b,1]
def p11 : M23 (K:=K) := !![0,0,1;0,0,0]
def pMixed (a d : K) : M23 (K:=K) := !![1,-1,-a;1-d,-(1-d),-a*(1-d)]

theorem mixed730_refine (a b d delta : K) (r : Fin 3→K)
    (k9 k10 k11 kmix : K) (v : M23 (K:=K))
    (hb : b≠0) (hdelta : delta≠0) (hr : r≠0) (hv : v≠0)
    (h9 : ∀ i j,k9*p9 d i j = -r 0*v i j)
    (h10 : ∀ i j,k10*p10 b i j = -r 1*v i j)
    (h11 : ∀ i j,k11*p11 i j = -r 2*v i j)
    (hmix : ∀ i j,kmix*pMixed a d i j = -(delta-a*r 0)*v i j) :
    delta=a*r 0 ∧ r 0≠0 ∧ r 1=0 ∧
      (∀ i,v i 0=0 ∧ v i 1=0) ∧ (r 2≠0→d=1) := by
  classical
  have hkill (k : K) (h : ∀ i j,k*v i j=0) : k=0 := by
    by_contra hn
    apply hv
    ext i j
    exact (mul_eq_zero.mp (h i j)).resolve_left hn
  have hδ : delta-a*r 0=0 := by
    by_contra hn
    have hk : kmix≠0 := by
      intro hk
      apply hn
      have hh := hkill (-(delta-a*r 0)) (fun i j => by simpa [hk] using (hmix i j).symm)
      exact neg_eq_zero.mp hh
    have h00 : v 0 0≠0 := by
      intro hz
      have he := hmix 0 0
      apply hk
      simpa [pMixed,hz] using he
    have hz0 : r 0=0 := by
      have he := h9 0 0
      simp [p9] at he
      exact he.resolve_right h00
    have hz1 : r 1=0 := by
      have he := h10 0 0
      simp [p10] at he
      exact he.resolve_right h00
    have hz2 : r 2=0 := by
      have he := h11 0 0
      simp [p11] at he
      exact he.resolve_right h00
    apply hr
    funext j
    fin_cases j <;> assumption
  have hδ' : delta=a*r 0 := sub_eq_zero.mp hδ
  have hr0 : r 0≠0 := by intro hz; exact hdelta (by rwa [hδ',hz,mul_zero])
  have hk9 : k9≠0 := by
    intro hk
    have hh := hkill (-r 0) (fun i j => by simpa [hk] using (h9 i j).symm)
    exact hr0 (neg_eq_zero.mp hh)
  have hz (i : Fin 2) : v i 0=0 ∧ v i 1=0 := by
    constructor
    · have he := h9 i 0
      have hp : p9 d i 0=0 := by fin_cases i <;> simp [p9]
      rw [hp,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hr0)
    · have he := h9 i 1
      have hp : p9 d i 1=0 := by fin_cases i <;> simp [p9]
      rw [hp,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr hr0)
  have hk10 : k10=0 := by
    have he := h10 1 1
    have he' : k10*b=0 := by simpa [p10,(hz 1).2] using he
    exact (mul_eq_zero.mp he').resolve_right hb
  have hr1 : r 1=0 := by
    have hh := hkill (-r 1) (fun i j => by simpa [hk10] using (h10 i j).symm)
    exact neg_eq_zero.mp hh
  refine ⟨hδ',hr0,hr1,hz,?_⟩
  intro hn
  have he := h11 1 2
  have hv12 : v 1 2=0 := by
    have hh : 0 = -r 2*v 1 2 := by simpa [p11] using he
    exact (mul_eq_zero.mp hh.symm).resolve_left (neg_ne_zero.mpr hn)
  have he' := h9 1 2
  have hh : k9*(1-d)=0 := by simpa [p9,hv12] using he'
  have hd := (mul_eq_zero.mp hh).resolve_left hk9
  exact (sub_eq_zero.mp hd).symm

/-- Scalar-free consequence of the projected unknown matrix formula. -/
theorem proj730_unknown_zero (d k : K) (V : Matrix (Fin 3) (Fin 3) K)
    (v : M23 (K:=K)) (hk:k≠0)
    (h : ∀ i j,k*proj730 d V i j=v i j)
    (hz : ∀ i,v i 0=0 ∧ v i 1=0) :
    ∀ j : Fin 3,j≠2→V j 0=0 ∧ V j 1=d*V j 2 := by
  intro j hj
  have hj' : j=0∨j=1 := by omega
  have h0 := h 0 j
  have h1 := h 1 j
  have g : ∀ i,v i j=0 := fun i=>by rcases hj' with rfl|rfl; exact (hz i).1; exact (hz i).2
  have g0 : k*V j 0=0 := by simpa [proj730,g] using h0
  have g1 : k*(V j 1-d*V j 2)=0 := by simpa [proj730,g] using h1
  exact ⟨(mul_eq_zero.mp g0).resolve_left hk,sub_eq_zero.mp ((mul_eq_zero.mp g1).resolve_left hk)⟩

#print axioms mixed730_refine
#print axioms proj730_unknown_zero
end M3Low223
