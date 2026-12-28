import Projection
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace SecantArithmetic
open scoped Classical

inductive Gate (Y : Type) : Type
  | const : ℂ → Gate Y
  | scale : ℂ → Y → Gate Y
  | add : Y → Y → Gate Y
  | sub : Y → Y → Gate Y
  | mul : Y → Y → Gate Y
  | div : Y → Y → Gate Y

def Gate.eval {Y} (g : Gate Y) (v : Y → ℂ) : ℂ :=
  match g with
  | .const c => c
  | .scale c i => c * v i
  | .add i j => v i + v j
  | .sub i j => v i - v j
  | .mul i j => v i * v j
  | .div i j => v i / v j

def Gate.valid {Y} (g : Gate Y) (v : Y → ℂ) : Prop :=
  match g with
  | .div _ j => v j ≠ 0
  | _ => True

inductive Tape (X : Type) : Type → Type 1
  | nil : Tape X X
  | snoc {Y : Type} : {Y : Type} → Tape X Y → Gate Y → Tape X (Option Y)

variable {X Y : Type}
abbrev Form (X : Type) := (X → ℂ) →ₗ[ℂ] ℂ

def Tape.eval : {Y : Type} → Tape X Y → (X → ℂ) → Y → ℂ
  | _, .nil, x => x
  | _, .snoc p g, x => fun y => match y with
    | none => g.eval (p.eval x)
    | some j => p.eval x j

def Tape.valid : {Y : Type} → Tape X Y → (X → ℂ) → Prop
  | _, .nil, _ => True
  | _, .snoc p g, x => p.valid x ∧ g.valid (p.eval x)

def Gate.linWeight (g : Gate Y) (w : Y → Form X) : Form X :=
  match g with
  | .const _ => 0
  | .scale c i => c • w i
  | .add i j => w i + w j
  | .sub i j => w i - w j
  | .mul _ _ | .div _ _ => 0

def Gate.logWeight (g : Gate Y) (w : Y → Form X) : Form X :=
  match g with
  | .const _ => 0
  | .scale _ i => w i
  | .add i _ | .sub i _ => w i
  | .mul i j => w i + w j
  | .div i j => w i - w j

def Gate.linConstraints (g : Gate Y) (w : Y → Form X) : List (Form X) :=
  match g with
  | .mul i j | .div i j => [w i,w j]
  | _ => []

def Gate.logConstraints (g : Gate Y) (w : Y → Form X) : List (Form X) :=
  match g with
  | .add i j | .sub i j => [w i-w j]
  | _ => []

def Gate.addCost (g : Gate Y) : ℕ :=
  match g with
  | .add .. | .sub .. => 1
  | _ => 0

def Gate.mulCost (g : Gate Y) : ℕ :=
  match g with
  | .mul .. | .div .. => 1
  | _ => 0

def Tape.linWeight : {Y : Type} → Tape X Y → Y → Form X
  | _, .nil => LinearMap.proj
  | _, .snoc p g => fun y => match y with
    | none => g.linWeight p.linWeight
    | some j => p.linWeight j

def Tape.logWeight : {Y : Type} → Tape X Y → Y → Form X
  | _, .nil => LinearMap.proj
  | _, .snoc p g => fun y => match y with
    | none => g.logWeight p.logWeight
    | some j => p.logWeight j

def Tape.linConstraints : {Y : Type} → Tape X Y → List (Form X)
  | _, .nil => []
  | _, .snoc p g => p.linConstraints ++ g.linConstraints p.linWeight

def Tape.logConstraints : {Y : Type} → Tape X Y → List (Form X)
  | _, .nil => []
  | _, .snoc p g => p.logConstraints ++ g.logConstraints p.logWeight

def Tape.addCost : {Y : Type} → Tape X Y → ℕ
  | _, .nil => 0
  | _, .snoc p g => p.addCost + g.addCost

def Tape.mulCost : {Y : Type} → Tape X Y → ℕ
  | _, .nil => 0
  | _, .snoc p g => p.mulCost + g.mulCost

theorem Tape.lin_length (p : Tape X Y) : p.linConstraints.length = 2*p.mulCost := by
  induction p with
  | nil => rfl
  | snoc p g ih =>
    cases g <;> simp [Tape.linConstraints, Tape.mulCost, Gate.linConstraints, Gate.mulCost, ih] <;> omega

theorem Tape.log_length (p : Tape X Y) : p.logConstraints.length = p.addCost := by
  induction p with
  | nil => rfl
  | snoc p g ih =>
    cases g <;> simp [Tape.logConstraints, Tape.addCost, Gate.logConstraints, Gate.addCost, ih]

theorem Gate.lin_invariant (g : Gate Y) (w : Y → Form X) (u v : Y → ℂ)
    (d : X → ℂ) (hw : ∀ i, u i - v i = w i d)
    (hc : ∀ f ∈ g.linConstraints w, f d = 0) :
    g.eval u - g.eval v = g.linWeight w d ∧ (g.valid u ↔ g.valid v) := by
  cases g with
  | const c => simp [Gate.eval, Gate.valid, Gate.linWeight]
  | scale c i =>
    simp only [Gate.eval, Gate.valid, iff_self, and_true, Gate.linWeight, LinearMap.smul_apply, smul_eq_mul]
    rw [← hw i]; ring
  | add i j =>
    simp only [Gate.eval, Gate.valid, iff_self, and_true, Gate.linWeight, LinearMap.add_apply]
    rw [← hw i, ← hw j]; ring
  | sub i j =>
    simp only [Gate.eval, Gate.valid, iff_self, and_true, Gate.linWeight, LinearMap.sub_apply]
    rw [← hw i, ← hw j]; ring
  | mul i j =>
    have hi := hc (w i) (by simp [Gate.linConstraints])
    have hj := hc (w j) (by simp [Gate.linConstraints])
    have h1 : u i = v i := sub_eq_zero.mp ((hw i).trans hi)
    have h2 : u j = v j := sub_eq_zero.mp ((hw j).trans hj)
    simp [Gate.eval, Gate.valid, Gate.linWeight,h1,h2]
  | div i j =>
    have hi := hc (w i) (by simp [Gate.linConstraints])
    have hj := hc (w j) (by simp [Gate.linConstraints])
    have h1 : u i = v i := sub_eq_zero.mp ((hw i).trans hi)
    have h2 : u j = v j := sub_eq_zero.mp ((hw j).trans hj)
    simp [Gate.eval, Gate.valid, Gate.linWeight,h1,h2]

theorem Tape.lin_invariant (p : Tape X Y) (u v : X → ℂ)
    (hc : ∀ f ∈ p.linConstraints, f (u-v) = 0) :
    (∀ i, p.eval u i - p.eval v i = p.linWeight i (u-v)) ∧
      (p.valid u ↔ p.valid v) := by
  induction p with
  | nil => simp [Tape.eval, Tape.valid, Tape.linWeight]
  | snoc p g ih =>
    have h := ih (fun f hf => hc f (List.mem_append_left _ hf))
    have hg := g.lin_invariant p.linWeight (p.eval u) (p.eval v) (u-v) h.1
      (fun f hf => hc f (List.mem_append_right _ hf))
    constructor
    · intro i
      cases i with
      | none => exact hg.1
      | some i => exact h.1 i
    · exact and_congr h.2 hg.2

theorem Gate.log_invariant (g : Gate Y) (w : Y → Form X) (u v : Y → ℂ)
    (d : X → ℂ) (hw : ∀ i, u i = Complex.exp (w i d) * v i)
    (hc : ∀ f ∈ g.logConstraints w, f d = 0) :
    g.eval u = Complex.exp (g.logWeight w d) * g.eval v ∧ (g.valid u ↔ g.valid v) := by
  cases g with
  | const c => simp [Gate.eval, Gate.valid, Gate.logWeight]
  | scale c i => simp [Gate.eval, Gate.valid, Gate.logWeight, hw]; ring
  | add i j =>
    have he := hc (w i-w j) (by simp [Gate.logConstraints])
    have h : w i d = w j d := sub_eq_zero.mp he
    simp [Gate.eval, Gate.valid, Gate.logWeight, hw, ← h, mul_add]
  | sub i j =>
    have he := hc (w i-w j) (by simp [Gate.logConstraints])
    have h : w i d = w j d := sub_eq_zero.mp he
    simp [Gate.eval, Gate.valid, Gate.logWeight, hw, ← h, mul_sub]
  | mul i j =>
    simp [Gate.eval, Gate.valid, Gate.logWeight, hw, Complex.exp_add]
    ring
  | div i j =>
    constructor
    · simp [Gate.eval, Gate.logWeight, hw, Complex.exp_sub, div_mul_div_comm]
    · simp [Gate.valid, hw, Complex.exp_ne_zero]

theorem Tape.log_invariant (p : Tape X Y) (u v d : X → ℂ)
    (huv : ∀ i, u i = Complex.exp (d i) * v i)
    (hc : ∀ f ∈ p.logConstraints, f d = 0) :
    (∀ i, p.eval u i = Complex.exp (p.logWeight i d) * p.eval v i) ∧
      (p.valid u ↔ p.valid v) := by
  induction p with
  | nil => simpa [Tape.eval, Tape.valid, Tape.logWeight] using huv
  | snoc p g ih =>
    have h := ih (fun f hf => hc f (List.mem_append_left _ hf))
    have hg := g.log_invariant p.logWeight (p.eval u) (p.eval v) d h.1
      (fun f hf => hc f (List.mem_append_right _ hf))
    constructor
    · intro i
      cases i with
      | none => exact hg.1
      | some i => exact h.1 i
    · exact and_congr h.2 hg.2

def constraintMap (l : List (Form X)) : (X → ℂ) →ₗ[ℂ] (Fin l.length → ℂ) :=
  LinearMap.pi fun i => l.get i

theorem constraintMap_ker (l : List (Form X)) (x : X → ℂ)
    (h : constraintMap l x = 0) : ∀ f ∈ l, f x = 0 := by
  intro f hf
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hf
  rw [← hi]
  exact congrFun h i

open MvPolynomial
abbrev Poly (X : Type) := MvPolynomial X ℂ

def Gate.pair (g : Gate Y) (p : Y → Poly X × Poly X) : Poly X × Poly X :=
  match g with
  | .const c => (C c,1)
  | .scale c i => (C c*(p i).1,(p i).2)
  | .add i j => ((p i).1*(p j).2+(p j).1*(p i).2,(p i).2*(p j).2)
  | .sub i j => ((p i).1*(p j).2-(p j).1*(p i).2,(p i).2*(p j).2)
  | .mul i j => ((p i).1*(p j).1,(p i).2*(p j).2)
  | .div i j => ((p i).1*(p j).2,(p i).2*(p j).1)

def Gate.guard (g : Gate Y) (p : Y → Poly X × Poly X) : Poly X :=
  match g with
  | .div _ j => (p j).1
  | _ => 1

def Tape.pair : {Y : Type} → Tape X Y → Y → Poly X × Poly X
  | _, .nil => fun i => (MvPolynomial.X i,1)
  | _, .snoc p g => fun y => match y with
    | none => g.pair p.pair
    | some i => p.pair i

def Tape.guard : {Y : Type} → Tape X Y → Poly X
  | _, .nil => 1
  | _, .snoc p g => p.guard * g.guard p.pair

theorem Gate.guard_iff (g : Gate Y) (p : Y → Poly X × Poly X) (u : Y → ℂ)
    (x : X → ℂ) (h : ∀ i, u i = MvPolynomial.eval x (p i).1 / MvPolynomial.eval x (p i).2 ∧ MvPolynomial.eval x (p i).2 ≠ 0) :
    g.valid u ↔ MvPolynomial.eval x (g.guard p) ≠ 0 := by
  cases g <;> simp [Gate.valid,Gate.guard,(h _).1,(h _).2,div_ne_zero_iff]

theorem Gate.pair_correct (g : Gate Y) (p : Y → Poly X × Poly X) (u : Y → ℂ)
    (x : X → ℂ) (h : ∀ i, u i = MvPolynomial.eval x (p i).1 / MvPolynomial.eval x (p i).2 ∧ MvPolynomial.eval x (p i).2 ≠ 0)
    (hg : g.valid u) :
    g.eval u = MvPolynomial.eval x (g.pair p).1 / MvPolynomial.eval x (g.pair p).2 ∧ MvPolynomial.eval x (g.pair p).2 ≠ 0 := by
  cases g with
  | const c => simp [Gate.eval, Gate.pair]
  | scale c i => simp [Gate.eval, Gate.pair, (h i).1, (h i).2, mul_div_assoc]
  | add i j =>
    simp only [Gate.eval, Gate.pair, map_add, map_mul, mul_ne_zero_iff, (h i).2, (h j).2,
      and_self, and_true, (h i).1,(h j).1]
    refine ⟨?_, (h i).2, (h j).2⟩
    field_simp [(h i).2, (h j).2]
  | sub i j =>
    simp only [Gate.eval, Gate.pair, map_sub, map_mul, mul_ne_zero_iff, (h i).2, (h j).2,
      and_self, and_true, (h i).1,(h j).1]
    refine ⟨?_, (h i).2, (h j).2⟩
    field_simp [(h i).2, (h j).2]
  | mul i j =>
    simp [Gate.eval, Gate.pair, (h i).1, (h j).1, (h i).2, (h j).2, div_mul_div_comm]
  | div i j =>
    have hn : MvPolynomial.eval x (p j).1 ≠ 0 := by
      simpa [Gate.valid,(h j).1,div_ne_zero_iff,(h j).2] using hg
    simp [Gate.eval, Gate.pair, (h i).1, (h j).1, (h i).2, (h j).2, hn, div_div_eq_mul_div, mul_comm]
    field_simp [(h i).2, (h j).2, hn]

theorem Tape.guard_correct (p : Tape X Y) (x : X → ℂ) :
    (p.valid x ↔ MvPolynomial.eval x p.guard ≠ 0) ∧
      (p.valid x → ∀ i, p.eval x i = MvPolynomial.eval x (p.pair i).1 / MvPolynomial.eval x (p.pair i).2 ∧
        MvPolynomial.eval x (p.pair i).2 ≠ 0) := by
  induction p with
  | nil => simp [Tape.valid,Tape.guard,Tape.eval,Tape.pair]
  | snoc p g ih =>
    constructor
    · change (p.valid x ∧ g.valid (p.eval x)) ↔ MvPolynomial.eval x (p.guard * g.guard p.pair) ≠ 0
      rw [map_mul,mul_ne_zero_iff,← ih.1]
      exact and_congr_right fun h => g.guard_iff p.pair (p.eval x) x (ih.2 h)
    · intro hv i
      have hp : p.valid x := hv.1
      cases i with
      | none => exact g.pair_correct p.pair (p.eval x) x (ih.2 hp) hv.2
      | some i => exact ih.2 hp i

def Computes (t : Tape X Y) (out : Y) (P : Poly X) : Prop :=
  (∃ x, t.valid x) ∧ ∀ x, t.valid x → t.eval x out = MvPolynomial.eval x P

theorem Tape.guard_ne_zero (p : Tape X Y) (h : ∃ x, p.valid x) : p.guard ≠ 0 := by
  obtain ⟨x,hx⟩ := h
  intro he
  exact ((p.guard_correct x).1.mp hx) (by simp [he])

theorem exists_nonzero_eval (P : Poly X) (h : P ≠ 0) : ∃ x, MvPolynomial.eval x P ≠ 0 := by
  by_contra hn
  push_neg at hn
  apply h
  exact MvPolynomial.funext (fun x => by simp [hn x])

theorem mul_barrier {a b c h r : ℕ} {Y : Type} (t : Tape (Idx a b c) Y) (out : Y)
    (P : Poly (Idx a b c)) (hP : P ≠ 0) (ht : Computes t out P)
    (heq : ∀ x, RankLE r x → MvPolynomial.eval x P = 0)
    (hr : 3*h^2 ≤ r) : h^3 < 2*t.mulCost+1 := by
  by_contra hh
  let l := t.linConstraints ++ [t.linWeight out]
  let L := constraintMap l
  have hL : Module.finrank ℂ L.range ≤ h^3 := by
    have hm := Submodule.finrank_le L.range
    simp only [Module.finrank_fin_fun] at hm
    have hl : l.length = 2*t.mulCost+1 := by simp [l,t.lin_length]
    change Module.finrank ℂ L.range ≤ h^3
    exact hm.trans (by rw [hl]; omega)
  let F := L.rangeRestrict
  have hF : Function.Surjective F := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨S,hS,hR⟩ := projection_cover (a:=a) (b:=b) (c:=c) h L.range F hF hL
  obtain ⟨u,hu⟩ := exists_nonzero_eval (P*t.guard) (mul_ne_zero hP (t.guard_ne_zero ht.1))
  have huP : MvPolynomial.eval u P ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hu)).1
  have huG : MvPolynomial.eval u t.guard ≠ 0 := (mul_ne_zero_iff.mp (by simpa using hu)).2
  have huV := (t.guard_correct u).1.mpr huG
  have hf : F u ∈ S.map F := by simp [hS]
  obtain ⟨v,hv,hvv⟩ := Submodule.mem_map.mp hf
  have hc : L (u-v) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hvv).symm
  have hw := constraintMap_ker l (u-v) hc
  have hinv := t.lin_invariant u v (fun f hf => hw f (List.mem_append_left _ hf))
  have hvV := hinv.2.mp huV
  have hval : t.eval u out = t.eval v out :=
    sub_eq_zero.mp ((hinv.1 out).trans (hw _ (by simp [l])))
  have hzero := heq v ((hR v hv).mono hr)
  exact huP ((ht.2 u huV).symm.trans (hval.trans ((ht.2 v hvV).trans hzero)))

end SecantArithmetic
