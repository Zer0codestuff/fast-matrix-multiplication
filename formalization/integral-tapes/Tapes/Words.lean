module
public import Tapes.Reduction

/-! A graded presentation using ordered words. The relations impose exterior and symmetric products. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

open Module
abbrev Bit := Fin 2
abbrev Ax := Bit × Bit
abbrev Lane (n : ℕ) := Bit × Fin n
abbrev Word (I : Type) (d : ℕ) := (Fin d → Ax) × Ax × Ax × I
abbrev Raw (K I : Type) (d : ℕ) := Word I d → K
abbrev Slices (K I J : Type) := Ax → Matrix I J K

variable {V : Type} [AddCommGroup V] [Module K V]
  {d : ℕ} [Fintype I]

def pin {U : Type} (i : U) : U → K := Pi.single i 1

theorem pin_at {U : Type} [DecidableEq U] (i j : U) :
    (pin i : U → K) j = if j = i then 1 else 0 := by
  simp [pin,Pi.single_apply,eq_comm]

def send (f : I → V) : (I → K) →ₗ[K] V := (Pi.basisFun K I).constr K f

theorem send_pin (f : I → V) (i : I) : send (K:=K) f (pin i) = f i := by
  rw [send,pin,← Pi.basisFun_apply, Basis.constr_basis]

theorem send_apply (f : I → V) (x : I → K) : send f x = ∑ i, x i • f i := by
  simp only [send,Basis.constr_apply_fintype, Basis.equivFun_apply,Pi.basisFun_repr]

theorem rebuild (x : I → K) : ∑ i, x i • pin i = x := by
  ext i
  simp [Finset.sum_apply,pin_at]

theorem by_pins (P : (I → K) → Prop) (hz : P 0) (ha : ∀ u v, P u → P v → P (u+v))
    (hs : ∀ (c : K) v, P v → P (c • v)) (hp : ∀ i, P (pin i)) (x : I → K) : P x := by
  rw [← rebuild x]
  generalize (univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert a s h ih => rw [sum_insert h]; exact ha _ _ (hs _ _ (hp a)) ih

theorem send_ext (f g : (I → K) →ₗ[K] V) (h : ∀ i, f (pin i) = g (pin i)) : f = g := by
  apply (Pi.basisFun K I).ext
  simpa only [Pi.basisFun_apply,pin] using h

omit [Fintype I] in
theorem Links.pin' (i : I) : Links O (pin i) (pin i) := Links.single i

omit [Fintype I] in
theorem Links.lift (x : I → Red O) : ∃ v, Links O v x := by
  choose v h using fun i => Falls.lift (x i)
  exact ⟨v,h⟩

theorem Links.send {f : I → J → L} {g : I → J → Red O} {v : I → L} {w : I → Red O}
    (h : Links O v w) (hf : ∀ i, Links O (f i) (g i)) :
    Links O (Rect.send f v) (Rect.send g w) := by
  rw [send_apply, send_apply]
  exact Links.sum _ fun i _ => (hf i).smul (h i)

def headWord (a b : Ax) (i : I) : Word I 0 := (Fin.elim0,a,b,i)
def cons (x : Ax) (w : Word I d) : Word I (d+1) :=
  (Fin.cons (α:=fun _ => Ax) x w.1,w.2)

omit [Fintype I] in
theorem word_zero (w : Word I 0) : ∃ a b i, w = headWord a b i :=
  ⟨w.2.1,w.2.2.1,w.2.2.2,Prod.ext (Subsingleton.elim _ _) rfl⟩
omit [Fintype I] in
theorem word_succ (w : Word I (d+1)) : ∃ x v, w = cons x v :=
  ⟨w.1 0,(Fin.tail w.1,w.2),Prod.ext (Fin.cons_self_tail w.1).symm rfl⟩

def atom (a b : Ax) (i : I) : Raw K I 0 := pin (headWord a b i)
def tick (x : Ax) : Raw K I d →ₗ[K] Raw K I (d+1) := send fun w => pin (cons x w)
theorem tick_pin (x : Ax) (w : Word I d) : tick (K:=K) x (pin w) = pin (cons x w) :=
  send_pin _ _

theorem Links.tick {v : Raw L I d} {w : Raw (Red O) I d} (h : Links O v w) (x : Ax) :
    Links O (Rect.tick x v) (Rect.tick x w) := h.send fun _ => Links.pin' _

def rowRel (G : Slices K I J) (b : Ax) (j : J) : Raw K I 0 :=
  ∑ a, ∑ i, G a i j • atom a b i

inductive Rel (G : Slices K I J) : ∀ {d : ℕ}, Raw K I d → Prop where
  | zero {d : ℕ} : Rel G (0 : Raw K I d)
  | add {d : ℕ} {u v : Raw K I d} : Rel G u → Rel G v → Rel G (u+v)
  | smul {d : ℕ} (c : K) {u : Raw K I d} : Rel G u → Rel G (c • u)
  | alt (a : Ax) (i : I) : Rel G (atom a a i)
  | skew (a b : Ax) (i : I) : Rel G (atom a b i + atom b a i)
  | row (b : Ax) (j : J) : Rel G (rowRel G b j)
  | point (b : Ax) (i : I) : Rel G (∑ a, tick a (atom a b i))
  | grow {d : ℕ} (x : Ax) {v : Raw K I d} : Rel G v → Rel G (tick x v)
  | swap {d : ℕ} (x y : Ax) (v : Raw K I d) : Rel G (tick x (tick y v) - tick y (tick x v))

def rels (G : Slices K I J) (d : ℕ) : Space K (Word I d) where
  carrier := {v | Rel G v}
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := .smul

theorem mem_rels {G : Slices K I J} {v : Raw K I d} : v ∈ rels G d ↔ Rel G v := Iff.rfl

theorem Rel.sum {G : Slices K I J} {U : Type} (s : Finset U) {f : U → Raw K I d}
    (h : ∀ u ∈ s, Rel G (f u)) : Rel G (∑ u ∈ s, f u) :=
  (rels G d).sum_mem h
theorem Rel.sub {G : Slices K I J} {u v : Raw K I d} (h : Rel G u) (g : Rel G v) :
    Rel G (u-v) := (rels G d).sub_mem h g

theorem rels_red {G : Slices L I J} {H : Slices (Red O) I J}
    (h : ∀ a i j, Falls O (G a i j) (H a i j)) (d : ℕ) :
    rels H d ≤ red O (rels G d) := by
  intro v hv
  rw [mem_rels] at hv
  induction hv with
  | zero => exact Submodule.zero_mem _
  | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ ih => exact Submodule.smul_mem _ c ih
  | alt a i => exact ⟨_,mem_rels.mpr (.alt a i),Links.pin' _⟩
  | skew a b i => exact ⟨_,mem_rels.mpr (.skew a b i),(Links.pin' _).add (Links.pin' _)⟩
  | row b j => exact ⟨_,mem_rels.mpr (.row b j), Links.sum _ fun a _ =>
      Links.sum _ fun i _ => (Links.pin' _).smul (h a i j)⟩
  | point b i => exact ⟨_,mem_rels.mpr (.point b i), Links.sum _ fun a _ =>
      (Links.pin' _).tick a⟩
  | grow x _ ih =>
    obtain ⟨_,hv,e⟩ := ih
    exact ⟨_,mem_rels.mpr (.grow x hv),e.tick x⟩
  | swap x y v =>
    obtain ⟨_,e⟩ := Links.lift v
    exact ⟨_,mem_rels.mpr (.swap x y _),((e.tick y).tick x).sub ((e.tick x).tick y)⟩

end Tapes.Rect
