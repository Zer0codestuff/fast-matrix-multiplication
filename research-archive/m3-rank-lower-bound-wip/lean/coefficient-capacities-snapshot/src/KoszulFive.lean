import NativeKoszul
/-! Explicit all-characteristic exterior-square to exterior-cube wedge map
on five coordinates. The index subtype includes each increasing pair/triple
exactly once; no division by 2 or 3. -/
namespace M3Native
variable {K : Type*} [Field K]

abbrev Pair5 := {a : Fin 5×Fin 5 // a.1<a.2}
abbrev Triple5 := {a : Fin 5×Fin 5×Fin 5 // a.1<a.2.1∧a.2.1<a.2.2}

def pair5 (i j : Fin 5) (h : i<j) : Pair5 := ⟨(i,j),h⟩
def pLo (p : Pair5) := p.val.1
def pHi (p : Pair5) := p.val.2
def tLo (t : Triple5) := t.val.1
def tMid (t : Triple5) := t.val.2.1
def tHi (t : Triple5) := t.val.2.2
def tLM (t : Triple5) : Pair5 := pair5 (tLo t) (tMid t) t.property.1
def tLH (t : Triple5) : Pair5 := pair5 (tLo t) (tHi t) (t.property.1.trans t.property.2)
def tMH (t : Triple5) : Pair5 := pair5 (tMid t) (tHi t) t.property.2

theorem pair5_card : Fintype.card Pair5=10 := by decide
theorem triple5_card : Fintype.card Triple5=10 := by decide

def wedgeOneFive (a : Fin 5→K) : (Fin 5→K) →ₗ[K] (Pair5→K) where
  toFun x p := a (pLo p)*x (pHi p)-a (pHi p)*x (pLo p)
  map_add' x y := by funext p; simp; ring
  map_smul' c x := by funext p; simp [smul_eq_mul]; ring

def wedgeTwoFive (a : Fin 5→K) : (Pair5→K) →ₗ[K] (Triple5→K) where
  toFun x t := a (tLo t)*x (tMH t)-a (tMid t)*x (tLH t)+a (tHi t)*x (tLM t)
  map_add' x y := by funext t; simp; ring
  map_smul' c x := by funext t; simp [smul_eq_mul]; ring

theorem wedgeOneTwo_zero (a : Fin 5→K) : (wedgeTwoFive a).comp (wedgeOneFive a)=0 := by
  apply LinearMap.ext
  intro x
  funext t
  change a (tLo t)*(a (tMid t)*x (tHi t)-a (tHi t)*x (tMid t))-
    a (tMid t)*(a (tLo t)*x (tHi t)-a (tHi t)*x (tLo t))+
    a (tHi t)*(a (tLo t)*x (tMid t)-a (tMid t)*x (tLo t))=0
  ring

theorem wedgeOneFive_ker_span {a : Fin 5→K} (ha : a≠0) :
    (wedgeOneFive a).ker≤K∙a := by
  obtain ⟨p,hp⟩ : ∃ p,a p≠0 := by
    by_contra! h
    apply ha
    exact funext h
  intro x hx
  apply Submodule.mem_span_singleton.mpr
  refine ⟨x p/(a p),?_⟩
  funext q
  change (x p/a p)*a q=x q
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff hp).mpr
  rcases lt_trichotomy p q with h|h|h
  · have hh := congrFun (LinearMap.mem_ker.mp hx) (pair5 p q h)
    change a p*x q-a q*x p=0 at hh
    simpa [mul_comm] using (sub_eq_zero.mp hh).symm
  · subst q
    ring
  · have hh := congrFun (LinearMap.mem_ker.mp hx) (pair5 q p h)
    change a q*x p-a p*x q=0 at hh
    simpa [mul_comm] using (sub_eq_zero.mp hh)

theorem wedgeTwoFive_rank_le (a : Fin 5→K) :
    Module.finrank K (wedgeTwoFive a).range≤6 := by
  by_cases ha : a=0
  · subst a
    have he : wedgeTwoFive (0:Fin 5→K)=0 := by
      apply LinearMap.ext
      intro x
      funext t
      change 0*x (tMH t)-0*x (tLH t)+0*x (tLM t)=0
      simp
    rw [he,LinearMap.range_zero,finrank_bot]
    omega
  · have hk := Submodule.finrank_mono (wedgeOneFive_ker_span ha)
    rw [finrank_span_singleton ha] at hk
    have hdim := LinearMap.finrank_range_add_finrank_ker (wedgeOneFive a)
    rw [Module.finrank_fintype_fun_eq_card] at hdim
    have hsub : (wedgeOneFive a).range≤(wedgeTwoFive a).ker := by
      rintro x ⟨y,rfl⟩
      apply LinearMap.mem_ker.mpr
      exact congrArg (fun f : (Fin 5→K)→ₗ[K](Triple5→K)=>f y) (wedgeOneTwo_zero a)
    have hdim2 := LinearMap.finrank_range_add_finrank_ker (wedgeTwoFive a)
    rw [Module.finrank_fintype_fun_eq_card,pair5_card] at hdim2
    have hl := Submodule.finrank_mono hsub
    simp only [Fintype.card_fin] at hdim
    omega

#print axioms wedgeOneTwo_zero
#print axioms wedgeOneFive_ker_span
#print axioms wedgeTwoFive_rank_le
end M3Native
