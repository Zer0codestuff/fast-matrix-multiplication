module

public import BinaryMatroid.Binary

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Set

variable {X Y F : Type} {m h k : ℕ}

/-- Equiprobable fibers, with the finite source sampled uniformly. -/
def Uniform (f : X → Y) : Prop :=
  ∀ a b, Nonempty ({x // f x = a} ≃ {x // f x = b})

theorem Uniform.count {f : X → Y} (hf : Uniform f) (a b : Y) :
    Nat.card {x // f x = a} = Nat.card {x // f x = b} :=
  Nat.card_congr (hf a b).some

theorem Uniform.lift {f : X → Y} (hf : Uniform f) (π : Equiv.Perm Y) :
    ∃ e : Equiv.Perm X, ∀ x, f (e x) = π (f x) := by
  let g := π.symm ∘ f
  let E : ∀ a, {x // f x = a} ≃ {x // g x = a} := fun a =>
    (hf a (π a)).some.trans ((Equiv.refl X).subtypeEquiv fun x => by
      change f x = π a ↔ π.symm (f x) = a
      rw [π.symm_apply_eq])
  exact ⟨Equiv.ofFiberEquiv E, fun x => π.symm_apply_eq.mp (Equiv.ofFiberEquiv_map E x)⟩

def restrictWord (S : Set (Fin m)) (x : Word F m) : S → F := fun i => x i

def KWise (k : ℕ) (f : X → Word F m) : Prop :=
  ∀ S : Set (Fin m), S.ncard ≤ k → Uniform (fun x => restrictWord S (f x))

theorem KWise.mono {f : X → Word F m} {k' : ℕ} (hf : KWise k f) (hk : k' ≤ k) :
    KWise k' f := fun S hs => hf S (hs.trans hk)

theorem code_uniform [Field F] (C : Submodule F (Word F m))
    (surj : ∀ S : Set (Fin m), S.ncard ≤ k →
      Function.Surjective (fun x : C => restrictWord S x.val)) (s : Word F m) :
    KWise k (fun x : C => s + x.val) := by
  intro S hs a b
  obtain ⟨v,hv⟩ := surj S hs (b-a)
  refine ⟨(Equiv.addRight v).subtypeEquiv fun x => ?_⟩
  have eq : restrictWord S (s + (↑(x + v) : Word F m)) =
      restrictWord S (s + x.val) + (b-a) := by
    rw [← hv]
    ext i
    exact (add_assoc _ _ _).symm
  change _ ↔ restrictWord S (s + (↑(x + v) : Word F m)) = b
  rw [eq, ← eq_sub_iff_add_eq, sub_sub_cancel]

def serialize (bin : F ≃ Word Bit h) (x : Word F m) : Word Bit (m*h) :=
  fun i => bin (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

/-- Only the symbols touched by the test are permuted. The serialization need not be linear. -/
theorem KWise.bits {f : X → Word F m} (hf : KWise k f) (bin : F ≃ Word Bit h) :
    KWise k (fun x => serialize bin (f x)) := by
  classical
  intro S hs a b
  let split : Fin (m*h) ≃ Fin m × Fin h := finProdFinEquiv.symm
  let T := (fun i => (split i).1) '' S
  have ht : T.ncard ≤ k := (Set.ncard_image_le).trans hs
  let mask : Word Bit (m*h) := fun i => if hi : i ∈ S then (b-a) ⟨i,hi⟩ else 0
  let π : Equiv.Perm (T → F) := Equiv.piCongrRight fun i =>
    (bin.trans (Equiv.addRight (fun j => mask (split.symm (i.val,j))))).trans bin.symm
  obtain ⟨e,he⟩ := (hf T ht).lift π
  refine ⟨e.subtypeEquiv fun x => ?_⟩
  have eq : restrictWord S (serialize bin (f (e x))) =
      restrictWord S (serialize bin (f x)) + (b-a) := by
    funext i
    let u : T := ⟨(split i.val).1, i.val, i.property, rfl⟩
    have hu := congrFun (he x) u
    change f (e x) u.val = bin.symm (bin (f x u.val) +
      (fun j => mask (split.symm (u.val,j)))) at hu
    change bin (f (e x) u.val) (split i.val).2 =
      bin (f x u.val) (split i.val).2 + (b-a) i
    rw [hu, bin.apply_symm_apply, Pi.add_apply]
    change _ + mask (split.symm (split i.val)) = _
    rw [split.symm_apply_apply]
    simp [mask, i.property]
  change _ ↔ restrictWord S (serialize bin (f (e x))) = b
  rw [eq, ← eq_sub_iff_add_eq, sub_sub_cancel]

end BinaryMatroid
