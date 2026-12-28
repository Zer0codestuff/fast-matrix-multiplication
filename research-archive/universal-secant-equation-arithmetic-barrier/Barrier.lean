import Tape
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
namespace SecantArithmetic
open MvPolynomial
open scoped Classical Topology

variable {X : Type} [Fintype X]

theorem polynomial_zero_of_locally_zero (P : Poly X) (z : X → ℂ)
    (h : ∀ᶠ x in 𝓝 z, eval x P = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro y
  let f : ℂ → X → ℂ := fun t i => z i + t * (y i-z i)
  let q : Polynomial ℂ := eval₂ Polynomial.C
    (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (y i-z i)) P
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hf0 : f 0 = z := by ext i; simp [f]
  have hq (t : ℂ) : q.eval t = eval (f t) P := by
    change Polynomial.evalRingHom t (eval₂ Polynomial.C _ P) = _
    rw [eval₂_comp_left]
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext a
      simp
    rw [hc]
    congr 1
    funext i
    simp [f]
  have hz : ∀ᶠ t : ℂ in 𝓝 0, q.eval t = 0 := by
    have ht := hf.continuousAt (x := 0)
    have h' : ∀ᶠ x in 𝓝 (f 0), eval x P = 0 := by simpa [hf0] using h
    filter_upwards [ht.eventually h'] with t ht
    exact (hq t).trans ht
  have hq0 : q = 0 := q.eq_zero_of_infinite_isRoot
    (infinite_of_mem_nhds (0 : ℂ) hz)
  have hf1 : f 1 = y := by ext i; simp [f]
  simpa [hq0,hf1] using (hq 1).symm

theorem pure_one {a b c : ℕ} : Pure (1 : Tensor a b c) := by
  exact ⟨1,1,1,by simp⟩

theorem exp_twist_open (R : (X → ℂ) →ₗ[ℂ] (X → ℂ)) :
    ∀ᶠ x : X → ℂ in 𝓝 1, ∃ z : X → ℂ,
      ∀ i, x i = (1 + R z i) * Complex.exp (z i - R z i) := by
  let G : (X → ℂ) → (X → ℂ) :=
    fun z i => (1 + R z i) * Complex.exp (z i - R z i)
  have hd : HasStrictFDerivAt G (ContinuousLinearMap.id ℂ (X → ℂ)) 0 := by
    apply hasStrictFDerivAt_pi''
    intro i
    let A : (X → ℂ) →L[ℂ] ℂ :=
      ((LinearMap.proj i).comp R).toContinuousLinearMap
    let B : (X → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i - A
    have ha : HasStrictFDerivAt (fun z : X → ℂ => 1 + A z) A 0 :=
      A.hasStrictFDerivAt.const_add 1
    have hb : HasStrictFDerivAt (fun z : X → ℂ => Complex.exp (B z)) B 0 := by
      have he := (Complex.hasStrictDerivAt_exp (B 0)).comp_hasStrictFDerivAt 0 B.hasStrictFDerivAt
      simpa only [Function.comp_def, map_zero, Complex.exp_zero, one_smul, ContinuousLinearMap.id_comp] using he
    have he := ha.mul hb
    have hder : (1 + A 0) • B + Complex.exp (B 0) • A = ContinuousLinearMap.proj i := by
      simp [B]
    rw [hder] at he
    change HasStrictFDerivAt (fun z : X → ℂ => (1 + A z) * Complex.exp (B z)) (ContinuousLinearMap.proj i) 0 at he
    change HasStrictFDerivAt (fun z : X → ℂ => (1 + A z) * Complex.exp (B z)) (ContinuousLinearMap.proj i) 0
    exact he
  have hd' : HasStrictFDerivAt G (ContinuousLinearEquiv.refl ℂ (X → ℂ) : _ →L[ℂ] _) 0 := hd
  have hG : G 0 = 1 := by ext i; simp [G]
  have hi := hd'.eventually_right_inverse
  rw [hG] at hi
  filter_upwards [hi] with x hx
  exact ⟨_, fun i => (congrFun hx i).symm⟩

theorem add_barrier {a b c h r : ℕ} {Y : Type} (t : Tape (Idx a b c) Y) (out : Y)
    (P : Poly (Idx a b c)) (hP : P ≠ 0) (ht : Computes t out P)
    (heq : ∀ x, RankLE r x → eval x P = 0)
    (hr : 1+3*h^2 ≤ r) : h^3 < t.addCost := by
  by_contra hh
  let l := t.logConstraints
  let L := constraintMap l
  have hL : Module.finrank ℂ L.range ≤ h^3 := by
    have hm := Submodule.finrank_le L.range
    simp only [Module.finrank_fin_fun] at hm
    have hl : l.length = t.addCost := t.log_length
    exact hm.trans (by rw [hl]; omega)
  let F := L.rangeRestrict
  have hF : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨S,hS,hR⟩ := projection_cover (a:=a) (b:=b) (c:=c) h L.range F hF hL
  let F' : S →ₗ[ℂ] L.range := F.comp S.subtype
  have hF' : Function.Surjective F' := by
    intro y
    have hy : y ∈ S.map F := by simp [hS]
    obtain ⟨x,hx,hxx⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x,hx⟩,hxx⟩
  obtain ⟨G,hG⟩ := F'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hF')
  let R : Tensor a b c →ₗ[ℂ] Tensor a b c := S.subtype.comp (G.comp F)
  have hRS (z : Tensor a b c) : R z ∈ S := (G (F z)).property
  have hLR (z : Tensor a b c) : L (R z) = L z := by
    have hd := LinearMap.congr_fun hG (F z)
    exact congrArg Subtype.val hd
  have hdom := exp_twist_open R
  have hzero : ∀ᶠ x : Tensor a b c in 𝓝 1, eval x (P*t.guard) = 0 := by
    filter_upwards [hdom] with x hx
    obtain ⟨z,hz⟩ := hx
    let y : Tensor a b c := 1 + R z
    let d : Tensor a b c := z - R z
    have huv (i : Idx a b c) : x i = Complex.exp (d i) * y i := by
      simpa [y,d,mul_comm] using hz i
    have hd : L d = 0 := by simp [d,hLR]
    have hc := constraintMap_ker l d hd
    have hinv := t.log_invariant x y d huv hc
    by_cases hxG : eval x t.guard = 0
    · simp [hxG]
    · have hxV := (t.guard_correct x).1.mpr hxG
      have hyV := hinv.2.mp hxV
      have hyr : RankLE r y := (RankLE.cons pure_one (hR (R z) (hRS z))).mono (by omega)
      have hyP := heq y hyr
      have hval := (ht.2 y hyV).trans hyP
      have hxP := (ht.2 x hxV).symm.trans (hinv.1 out)
      simp [hxP,hval]
  exact (mul_ne_zero hP (t.guard_ne_zero ht.1)) (polynomial_zero_of_locally_zero _ 1 hzero)

/-! The explicit CP sum formulation agrees with the inductive rank predicate. -/
theorem rankLE_iff_cp {a b c r : ℕ} (x : Tensor a b c) :
    RankLE r x ↔ ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i, x i = ∑ j, u j i.1 * v j i.2.1 * w j i.2.2 := by
  constructor
  · intro hx
    induction hx with
    | zero =>
      refine ⟨Fin.elim0,Fin.elim0,Fin.elim0,?_⟩
      simp
    | @cons r y z hy hz ih =>
      obtain ⟨u₀,v₀,w₀,hy⟩ := hy
      obtain ⟨u,v,w,hw⟩ := ih
      refine ⟨Fin.cons u₀ u,Fin.cons v₀ v,Fin.cons w₀ w,?_⟩
      intro i
      rw [Fin.sum_univ_succ]
      simp [hy i,hw i]
  · induction r generalizing x with
    | zero =>
      rintro ⟨u,v,w,h⟩
      have hx : x = 0 := by ext i; simpa using h i
      subst x
      exact RankLE.zero
    | succ r ih =>
      rintro ⟨u,v,w,h⟩
      let y : Tensor a b c := fun i => u 0 i.1 * v 0 i.2.1 * w 0 i.2.2
      let z : Tensor a b c := fun i => ∑ j : Fin r, u j.succ i.1 * v j.succ i.2.1 * w j.succ i.2.2
      have hy : Pure y := ⟨u 0,v 0,w 0,fun _ => rfl⟩
      have hz : RankLE r z := (ih z) ⟨fun j => u j.succ,fun j => v j.succ,fun j => w j.succ,fun _ => rfl⟩
      have he : x = y+z := by
        ext i
        rw [h i,Fin.sum_univ_succ]
        rfl
      rw [he]
      exact RankLE.cons hy hz

def IsSecantEquation {a b c : ℕ} (r : ℕ) (P : Poly (Idx a b c)) : Prop :=
  ∀ (u : Fin r → Fin a → ℂ) (v : Fin r → Fin b → ℂ) (w : Fin r → Fin c → ℂ),
    eval (fun i => ∑ j, u j i.1 * v j i.2.1 * w j i.2.2) P = 0

theorem IsSecantEquation.vanishes {a b c r : ℕ} {P : Poly (Idx a b c)}
    (he : IsSecantEquation r P) : ∀ x, RankLE r x → eval x P = 0 := by
  intro x hx
  obtain ⟨u,v,w,h⟩ := (rankLE_iff_cp x).mp hx
  rw [show x = (fun i => ∑ j, u j i.1 * v j i.2.1 * w j i.2.2) from funext h]
  exact he u v w

/-! Formal rational-output identity and semantic computation coincide for a valid tape.
This is a polynomial cross-multiplied equation, requiring no cancellation assumptions. -/
theorem computes_iff_formal {X Y : Type} (t : Tape X Y) (out : Y) (P : Poly X) :
    Computes t out P ↔ t.guard ≠ 0 ∧ (t.pair out).1 = P * (t.pair out).2 := by
  constructor
  · intro ht
    have hg := t.guard_ne_zero ht.1
    refine ⟨hg,?_⟩
    have hpoly : ((t.pair out).1 - P*(t.pair out).2)*t.guard = 0 := by
      apply MvPolynomial.funext
      intro x
      by_cases hx : eval x t.guard = 0
      · simp [hx]
      · have hv := (t.guard_correct x).1.mpr hx
        have hc := (t.guard_correct x).2 hv out
        have he := (ht.2 x hv).symm.trans hc.1
        have hn := (eq_div_iff hc.2).mp he
        simp [← hn]
    have hn : (t.pair out).1 - P*(t.pair out).2 = 0 := (mul_eq_zero.mp hpoly).resolve_right hg
    exact sub_eq_zero.mp hn
  · rintro ⟨hg,hp⟩
    obtain ⟨x,hx⟩ := exists_nonzero_eval t.guard hg
    refine ⟨⟨x,(t.guard_correct x).1.mpr hx⟩,?_⟩
    intro y hy
    have hc := (t.guard_correct y).2 hy out
    rw [hc.1,hp,map_mul,mul_div_assoc,div_self hc.2,mul_one]

/-- All nonzero polynomials vanishing on the rank-r secant require this many
nonlinear product/quotient gates even if all linear gates are free. -/
theorem universal_secant_mul_lower {a b c h r : ℕ} {Y : Type}
    (t : Tape (Idx a b c) Y) (out : Y) (P : Poly (Idx a b c))
    (hP : P ≠ 0) (hg : t.guard ≠ 0) (hp : (t.pair out).1 = P*(t.pair out).2)
    (he : IsSecantEquation r P) (hr : 3*h^2 ≤ r) :
    h^3 < 2*t.mulCost+1 :=
  mul_barrier t out P hP ((computes_iff_formal t out P).mpr ⟨hg,hp⟩) he.vanishes hr

/-- All nonzero polynomials vanishing on the rank-r secant require this many
additions/subtractions even with arbitrarily many free products and quotients. -/
theorem universal_secant_add_lower {a b c h r : ℕ} {Y : Type}
    (t : Tape (Idx a b c) Y) (out : Y) (P : Poly (Idx a b c))
    (hP : P ≠ 0) (hg : t.guard ≠ 0) (hp : (t.pair out).1 = P*(t.pair out).2)
    (he : IsSecantEquation r P) (hr : 1+3*h^2 ≤ r) :
    h^3 < t.addCost :=
  add_barrier t out P hP ((computes_iff_formal t out P).mpr ⟨hg,hp⟩) he.vanishes hr

#print axioms projection_cover
#print axioms computes_iff_formal
#print axioms rankLE_iff_cp
#print axioms mul_barrier
#print axioms add_barrier
#print axioms universal_secant_mul_lower
#print axioms universal_secant_add_lower
end SecantArithmetic
