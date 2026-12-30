module
public import Tapes.Exact

/-! A coordinate statement with the deleted left input absent from the index type. -/
@[expose] public section
noncomputable section
namespace Tapes.Laurent
variable {K A B D : Type} [Field K] {n r : ℕ} {m : Bool}

def pad (p : A → Prop) [DecidablePred p] (u : Subtype p × B × D → K)
    (i : A × B × D) : K :=
  if h : p i.1 then u (⟨i.1,h⟩,i.2) else 0

theorem rankLE.pad {p : A → Prop} [DecidablePred p] {u : Subtype p × B × D → K}
    (h : rankLE r u) : rankLE r (pad p u) := by
  obtain ⟨l,hl,e⟩ := h
  let extend (x : Subtype p → K) (i : A) := if hi : p i then x ⟨i,hi⟩ else 0
  refine ⟨l.map (fun v => (extend v.1, v.2)),by rw [List.length_map]; exact hl,fun i => ?_⟩
  rw [List.map_map]
  by_cases he : p i.1
  · simpa only [Laurent.pad,extend,he,dite_true,Function.comp_def] using e (⟨i.1,he⟩,i.2)
  simp [Laurent.pad,extend,he,Function.comp_def]

theorem borderLE.pad {p : A → Prop} [DecidablePred p] {u : Subtype p × B × D → K}
    (h : borderLE r u) : borderLE r (pad p u) := by
  intro F hF
  let g (i : A × B × D) : MvPolynomial (Subtype p × B × D) K :=
    if hi : p i.1 then MvPolynomial.X (⟨i.1,hi⟩,i.2) else 0
  let G := MvPolynomial.eval₂Hom MvPolynomial.C g F
  have E (w : Subtype p × B × D → K) :
      MvPolynomial.eval w G = MvPolynomial.eval (Laurent.pad p w) F := by
    have e : (MvPolynomial.eval w).comp MvPolynomial.C = RingHom.id K := by ext; simp
    have eq : (fun i => MvPolynomial.eval w (g i)) = Laurent.pad p w := by
      funext i; by_cases hi : p i.1 <;> simp [g,Laurent.pad,hi]
    rw [show G = _ from rfl,MvPolynomial.map_eval₂Hom,e,eq]
    rfl
  rw [← E]
  exact h G fun w hw => (E w).trans (hF _ hw.pad)

def keep (m : Bool) (x : Fin 2 × Fin n) : Bool := !(m && x.1.val == 0 && x.2.val == 0)

abbrev Input (n : ℕ) (m : Bool) := {x : Fin 2 × Fin n // keep m x = true}
abbrev Index (n : ℕ) (m : Bool) := Input n m × (Fin n × Fin 2) × (Fin 2 × Fin 2)

/-- The multiplication tensor in ordinary row, summation and column indices.
When masked, the coordinate (0,0) does not occur in the left input. -/
def tensor (K : Type) [Field K] (n : ℕ) (m : Bool) (i : Index n m) : K :=
  if i.1.val.1 = i.2.2.1 ∧ i.1.val.2 = i.2.1.1 ∧ i.2.1.2 = i.2.2.2 then 1 else 0

theorem tensor_entry (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) (i : Index n m) :
    mm K n m (i.1.val,i.2) = tensor K n m i := by
  rw [mmEntry _ n m hl hu]
  have hi := i.1.property
  unfold keep at hi
  simp only [entry,hi,Bool.and_true,Bool.and_eq_true,beq_iff_eq,tensor,and_assoc]

theorem padded (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    pad (fun x => keep m x = true) (tensor K n m) = mm K n m := by
  funext i
  by_cases h : keep m i.1 = true
  · rw [pad,dite_eq_left h]
    exact (tensor_entry K n m hl hu (⟨i.1,h⟩,i.2)).symm
  rw [pad,dite_eq_right h,mmEntry _ n m hl hu]
  unfold keep at h
  simp only [entry,Bool.and_eq_true,h,Bool.false_eq_true,and_false,ite_false]

theorem tensorLaurent (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    laurentLE (if m then 3*n-1 else 3*n+1) (tensor K n m) := by
  obtain ⟨_,h⟩ := certified n m hl hu
  rw [show tensor K n m = (fun i : Index n m => mm K n m (i.1.val,i.2)) from
    funext fun i => (tensor_entry K n m hl hu i).symm]
  exact tapeLaurent h (fun i : Input n m => basis K i.val) (basis K) (basis K)

theorem tensorGeometric (K : Type) [Field K] (n : ℕ) (m : Bool) {r : ℕ}
    (h : laurentLE r (tensor K n m)) :
    borderLE r (tensor (AlgebraicClosure K) n m) := by
  let j := algebraMap K (AlgebraicClosure K)
  have he : j ∘ tensor K n m = tensor (AlgebraicClosure K) n m := by
    funext i; simp [tensor,apply_ite j]
  rw [← he]
  exact h.baseChange j

theorem exactTensor (K : Type) [Field K] (n : ℕ) (m : Bool)
    (hl : 1 ≤ n) (hu : n ≤ if m then 4 else 7) :
    IsLeast {r | borderLE r (tensor (AlgebraicClosure K) n m)} (if m then 3*n-1 else 3*n+1) ∧
    IsLeast {r | laurentLE r (tensor K n m)} (if m then 3*n-1 else 3*n+1) := by
  have h := tensorLaurent K n m hl hu
  have e (r : ℕ) (w : borderLE r (tensor (AlgebraicClosure K) n m)) :
      (if m then 3*n-1 else 3*n+1) ≤ r := by
    have hw := w.pad
    rw [padded _ n m hl hu] at hw
    exact lower _ _ _ hl hu hw
  exact ⟨⟨tensorGeometric K n m h,fun r hr => e r hr⟩,
    h,fun r hr => e r (tensorGeometric K n m hr)⟩

end Tapes.Laurent
