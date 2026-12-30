module
public import StrongListColoring.Adjoint

/-! Loopless bracket products and their graded linear span. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial
open scoped Classical
variable {K V : Type*} [Field K]

/-- A word of oriented edges. No distinctness condition is imposed between edges. -/
inductive BracketProduct : (V → ℕ) → MvPolynomial V K → Prop where
  | empty : BracketProduct 0 1
  | edge {d f} {i j : V} : i ≠ j → BracketProduct d f →
      BracketProduct (raise i j d) (D K i j * f)

/-- Linear expressions in bracket products of exactly the indicated degrees. -/
inductive GraphSpan : (V → ℕ) → MvPolynomial V K → Prop where
  | zero {d} : GraphSpan d 0
  | one : GraphSpan 0 1
  | edge {d f} {i j : V} : i ≠ j → GraphSpan d f → GraphSpan (raise i j d) (D K i j * f)
  | sub {d f g} : GraphSpan d f → GraphSpan d g → GraphSpan d (f-g)
  | scale {d f} (c : K) : GraphSpan d f → GraphSpan d (C c * f)

theorem GraphSpan.add {d : V → ℕ} {f g : MvPolynomial V K}
    (hf : GraphSpan d f) (hg : GraphSpan d g) : GraphSpan d (f+g) := by
  simpa using hf.sub (GraphSpan.zero.sub hg)

theorem GraphSpan.nmul {d : V → ℕ} {f : MvPolynomial V K}
    (n : ℕ) (hf : GraphSpan d f) : GraphSpan d ((n : MvPolynomial V K)*f) := by
  simpa using GraphSpan.scale (n : K) hf

theorem GraphSpan.timesD {d : V → ℕ} {f : MvPolynomial V K}
    (hf : GraphSpan d f) (i j : V) : GraphSpan (raise i j d) (D K i j * f) := by
  by_cases h : i = j
  · subst i; simp [D,GraphSpan.zero]
  exact .edge h hf

theorem GraphSpan.bounded {d : V → ℕ} {f : MvPolynomial V K} (hf : GraphSpan d f) :
    Bounded d f := by
  induction hf with
  | zero => intro i; simp
  | one => intro i; simp
  | @edge d f i j _ _ h => exact h.timesD i j
  | sub _ _ h g => exact h.sub g
  | scale c _ h => exact h.const_mul c

theorem BracketProduct.span {d : V → ℕ} {f : MvPolynomial V K} (hf : BracketProduct d f) :
    GraphSpan d f := by
  induction hf with
  | empty => exact .one
  | edge h _ ih => exact .edge h ih

theorem BracketProduct.fixed {d : V → ℕ} {f : MvPolynomial V K} (hf : BracketProduct d f)
    (c : K) : shift c f = f := by
  induction hf with
  | empty => simp
  | edge _ _ ih => rw [map_mul, shift_D, ih]

def moveEnd (u w : V) (a : ℕ) (f : MvPolynomial V K) := a * f + D K w u * pderiv u f

theorem move_edge (u w i j : V) (d : V → ℕ) (f : MvPolynomial V K) :
    moveEnd u w (raise i j d u) (D K i j * f) =
      D K i j * moveEnd u w (d u) f +
      (if u = i then D K w j * f else 0) + (if u = j then D K i w * f else 0) := by
  by_cases h : u = i <;> by_cases k : u = j <;> subst_vars <;>
    simp [moveEnd, raise, bump, D, *] <;> ring

theorem GraphSpan.move {d : V → ℕ} {f : MvPolynomial V K} (hf : GraphSpan d f)
    (u w : V) (e : V → ℕ) (he : bump u e = bump w d) :
    GraphSpan e (moveEnd u w (d u) f) := by
  induction hf generalizing e with
  | zero => simpa [moveEnd] using (GraphSpan.zero (K := K) (d := e))
  | one => simp [moveEnd, GraphSpan.zero]
  | sub _ _ h g =>
    convert (h e he).sub (g e he) using 1
    simp only [moveEnd,map_sub]; ring
  | scale c _ h =>
    convert GraphSpan.scale c (h e he) using 1
    simp only [moveEnd,pderiv_C_mul]; ring
  | @edge d f i j hij hf ih =>
    rw [move_edge]
    apply GraphSpan.add
    · apply GraphSpan.add
      · by_cases hu : d u = 0
        · simp [moveEnd,hu,hf.bounded.vanish hu,GraphSpan.zero]
        let q := fun x => d x - if x = u then 1 else 0
        have hq : bump u q = d := by
          ext x; by_cases h : x = u
          · subst x; simp [bump,q]; omega
          simp [bump,q,h]
        have he' : e = raise i j (bump w q) := by
          ext x
          have a := congrFun he x
          have b := congrFun hq x
          simp only [raise,bump] at *
          omega
        rw [he']
        apply GraphSpan.edge hij
        apply ih
        ext x
        have := congrFun hq x
        simp only [bump] at *
        omega
      · split
        · subst i
          have : e = raise w j d := by
            ext x; have := congrFun he x; simp only [raise,bump] at *; omega
          rw [this]
          exact hf.timesD _ _
        · exact .zero
    · split
      · subst j
        have : e = raise i w d := by
          ext x; have := congrFun he x; simp only [raise,bump] at *; omega
        rw [this]
        exact hf.timesD _ _
      · exact .zero

set_option maxHeartbeats 1000000 in
theorem omega_edge {u v i j : V} (huv : u ≠ v) (hij : i ≠ j) (d : V → ℕ)
    (f : MvPolynomial V K) :
    Ω u v (raise i j d u) (raise i j d v) (D K i j * f) =
      D K i j * Ω u v (d u) (d v) f +
      (if u = i then moveEnd v j (d v) f else 0) -
      (if u = j then moveEnd v i (d v) f else 0) +
      (if v = j then moveEnd u i (d u) f else 0) -
      (if v = i then moveEnd u j (d u) f else 0) +
      (if u = i ∧ v = j then 2 * f else 0) -
      (if u = j ∧ v = i then 2 * f else 0) := by
  by_cases a : u = i <;> by_cases b : u = j <;> by_cases c : v = i <;> by_cases e : v = j <;>
    subst_vars <;> first | contradiction | (simp_all [Ω, moveEnd, raise, bump, D]; ring)

theorem GraphSpan.omega_grade {d : V → ℕ} {f : MvPolynomial V K} (hf : GraphSpan d f)
    {u v : V} (huv : u ≠ v) (e : V → ℕ) (he : raise u v e = d) :
    GraphSpan e (Ω u v (d u) (d v) f) := by
  induction hf generalizing e with
  | zero => simp [Ω,GraphSpan.zero]
  | one => simp [Ω,GraphSpan.zero]
  | sub _ _ h g => rw [omega_sub]; exact (h e he).sub (g e he)
  | scale c _ h => rw [omega_scale]; exact .scale c (h e he)
  | @edge d f i j hij hf ih =>
    rw [omega_edge huv hij]
    refine GraphSpan.sub (.add (.sub (.add (.sub (.add ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · by_cases h : d u = 0 ∨ d v = 0
      · rw [omega_boundary hf.bounded h, mul_zero]; exact .zero
      push Not at h
      obtain ⟨q,hq,_,_⟩ := lower_degrees huv d h.1 h.2
      have hh : e = raise i j q := by
        ext x
        have := congrFun he x
        have := congrFun hq x
        simp only [raise,bump] at *
        omega
      rw [hh]
      exact .edge hij (ih q hq.symm)
    · split
      · subst i; apply hf.move
        ext x; have := congrFun he x; simp only [raise,bump] at *; omega
      · exact .zero
    · split
      · subst j; apply hf.move
        ext x; have := congrFun he x; simp only [raise,bump] at *; omega
      · exact .zero
    · split
      · subst j; apply hf.move
        ext x; have := congrFun he x; simp only [raise,bump] at *; omega
      · exact .zero
    · split
      · subst i; apply hf.move
        ext x; have := congrFun he x; simp only [raise,bump] at *; omega
      · exact .zero
    · split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        have hh : e = d := by
          ext x; have := congrFun he x; simp only [raise,bump] at *; omega
        rw [hh]; simpa using hf.nmul 2
      · exact .zero
    · split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        have hh : e = d := by
          ext x; have := congrFun he x; simp only [raise,bump] at *; omega
        rw [hh]; simpa using hf.nmul 2
      · exact .zero

theorem GraphSpan.omega {u v : V} (huv : u ≠ v) {d : V → ℕ} {f : MvPolynomial V K}
    (hf : GraphSpan (raise u v d) f) : GraphSpan d (Ω u v (d u+1) (d v+1) f) := by
  simpa [raise,bump,huv,huv.symm] using hf.omega_grade huv d rfl

theorem GraphSpan.polynomial {u v : V} (huv : u ≠ v) {d : V → ℕ} {f : MvPolynomial V K}
    (hf : GraphSpan d f) {B} (hb : PolynomialIn (T u v (d u) (d v)) B) :
    GraphSpan d (B f) := by
  induction hb with
  | id => exact hf
  | sub _ _ h g => exact h.sub g
  | scale c _ h => exact .scale c h
  | step _ h => exact GraphSpan.omega huv (GraphSpan.edge huv h)

end StrongListColoring
