import SecantDegree.Energy

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical ComplexConjugate

abbrev BasisIdx {ι : Type} (d : ι → ℕ) := (i : ι) → Fin (d i)
abbrev Tensor {ι : Type} (d : ι → ℕ) := BasisIdx d → ℂ
abbrev Word {ι : Type} (d : ι → ℕ) (T : Type) := (i : ι) → T → Fin (d i)
abbrev Form {ι : Type} (d : ι → ℕ) (T : Type) := Word d T → ℂ

variable {ι T : Type} {d : ι → ℕ}

def move (p : ι → Perm T) (x : Word d T) : Word d T := fun i j => x i (p i j)

theorem move_mul (p q : ι → Perm T) (x : Word d T) :
    move (p * q) x = move q (move p x) := rfl

def shuffle (p : ι → Perm T) : Perm (Word d T) where
  toFun := move p
  invFun := move p⁻¹
  left_inv x := by rw [← move_mul, mul_inv_cancel]; rfl
  right_inv x := by rw [← move_mul, inv_mul_cancel]; rfl

def On (S : Finset T) (p : Perm T) := ∀ j ∉ S, p j = j

theorem On.mem {S : Finset T} {p : Perm T} (hp : On S p) {j : T} (hj : j ∈ S) : p j ∈ S := by
  by_contra h
  exact h ((p.injective (hp _ h)).symm ▸ hj)

def rows (ι : Type) (S : Finset T) : Subgroup (ι → Perm T) where
  carrier := {p | ∀ i, On S (p i)}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {p q} hp hq i j hj => by
    change p i (q i j) = j
    rw [hq i j hj,hp i j hj]
  inv_mem' := fun {p} hp i j hj => Perm.inv_eq_iff_eq.mpr (hp i j hj).symm

def Sym (S : Finset T) (f : Form d T) := ∀ p : ι → Perm T, (∀ i, On S (p i)) →
  ∀ x, f (move p x) = f x

def Diag (S : Finset T) (f : Form d T) := ∀ p : Perm T, On S p →
  ∀ x, f (move (fun _ => p) x) = f x

theorem Diag.mono {S R : Finset T} {f : Form d T} (h : Diag S f) (hr : R ⊆ S) :
    Diag R f := fun p hp => h p fun j hj => hp j (mt (@hr j) hj)

theorem separated {S R : Finset T} (h : Disjoint S R) {p q : ι → Perm T}
    (hp : ∀ i, On S (p i)) (hq : ∀ i, On R (q i)) (x : Word d T) :
    move p (move q x) = move q (move p x) := by
  funext i j
  change x i (q i (p i j)) = x i (p i (q i j))
  by_cases hj : j ∈ S
  · rw [hq i _ (disjoint_left.mp h ((hp i).mem hj)),hq i _ (disjoint_left.mp h hj)]
  · have hn : q i j ∉ S := by
      by_cases h' : j ∈ R
      · exact disjoint_right.mp h ((hq i).mem h')
      · rwa [hq i j h']
    rw [hp i _ hj,hp i _ hn]

variable [Fintype ι] [Fintype T]

/-- Joint Reynolds average over the direct product of independent site groups. -/
def project (S : Finset T) (f : Form d T) (x : Word d T) :=
  (∑ p : rows ι S, f (move p.val x)) / Fintype.card (rows ι S)

theorem project_sym (S : Finset T) (f : Form d T) : Sym S (project S f) := by
  intro p hp x
  unfold project
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (⟨p,hp⟩ : rows ι S)) _ _ fun _ => rfl

theorem Sym.project_eq {S : Finset T} {f : Form d T} (h : Sym S f) : project S f = f := by
  funext x
  unfold project
  rw [sum_congr rfl (g := fun _ => f x) (fun p _ => h _ p.property x)]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem project_selfAdjoint (S : Finset T) (f g : Form d T) :
    dot (project S f) g = dot f (project S g) := by
  simp only [dot, project, map_div₀, map_sum, map_natCast, mul_div_assoc', div_mul_eq_mul_div,
    mul_sum, sum_mul, ← sum_div]
  rw [sum_comm, sum_comm (s := univ) (t := (univ : Finset (rows ι S))) (f :=
    fun x p => g (move p.val x) * conj (f x))]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (rows ι S)) _ _ fun p => ?_
  refine Fintype.sum_equiv (shuffle p.val) _ _ fun x => ?_
  change g x * _ = g (move p.val⁻¹ (move p.val x)) * _
  rw [← move_mul,mul_inv_cancel]
  rfl

theorem project_energy (S : Finset T) (f : Form d T) :
    pair f (project S f) = energy (project S f) := by
  unfold pair energy
  rw [project_selfAdjoint S f (project S f), (project_sym S f).project_eq]

theorem project_absorb {S R : Finset T} (h : S ⊆ R) (f : Form d T) :
    project R (project S f) = project R f := by
  funext x
  unfold project
  simp_rw [← sum_div]
  rw [sum_comm]
  have e (q : rows ι S) : ∑ p : rows ι R, f (move q.val (move p.val x)) =
      ∑ p : rows ι R, f (move p.val x) := by
    let a : rows ι R := ⟨q.val, fun i j hj => q.property i j (mt (@h j) hj)⟩
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun _ => rfl
  simp_rw [e]
  simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem project_commute {S R : Finset T} (h : Disjoint S R) (f : Form d T) :
    project S (project R f) = project R (project S f) := by
  funext x
  unfold project
  simp_rw [← sum_div]
  rw [div_right_comm,sum_comm]
  congr 2
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    congrArg f (separated h q.property p.property x).symm

theorem Diag.project {R S : Finset T} {f : Form d T} (hf : Diag R f) (h : Disjoint S R) :
    Diag R (SecantDegree.project S f) := by
  intro p hp x
  unfold SecantDegree.project
  congr 1
  exact sum_congr rfl fun q _ => by
    rw [separated h q.property (fun _ => hp),hf _ hp]

theorem project_empty (f : Form d T) : project ∅ f = f := by
  apply Sym.project_eq
  intro p hp x
  have e : move p x = x := funext fun i => funext fun j => congrArg (x i) (hp i j (by simp))
  rw [e]

end SecantDegree
