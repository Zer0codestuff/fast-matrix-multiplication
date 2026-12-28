import SecantDegree.Growth

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical

variable {ι T : Type} [Fintype ι] [Fintype T] {d : ι → ℕ} {S A : Finset T}
  {f : Form d T}

inductive Cover : Finset T → List (Finset T) → Prop
  | nil : Cover ∅ []
  | cons {S A : Finset T} {L} : S ⊆ A → Cover (A \ S) L → Cover A (S :: L)

def projections (L : List (Finset T)) (f : Form d T) :=
  L.foldl (fun g S => project S g) f

def Blocks (A : Finset T) (l : T → ℕ) (g : Form d T) :=
  ∀ p : ι → Perm T, (∀ i, On A (p i)) → (∀ i j, l (p i j) = l j) →
  ∀ x, g (move p x) = g x

private theorem splitPerm (S : Finset T) (p : Perm T) (hp : ∀ j, p j ∈ S ↔ j ∈ S) :
    ∃ q : Perm T, (∀ j ∈ S, q j = j) ∧ (∀ j ∉ S, q j = p j) := by
  let q := fun j => if j ∈ S then j else p j
  have inj : Function.Injective q := by
    intro i j e
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [q,hi,hj] at e
    · exact e
    · exact (hj ((hp j).mp (e ▸ hi))).elim
    · exact (hi ((hp i).mp (e.symm ▸ hj))).elim
    · exact e
  exact ⟨Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card q).mpr ⟨inj,rfl⟩),
    fun _ hj => ite_eq_left hj,fun _ hj => ite_eq_right hj⟩

private theorem extend_blocks {l : T → ℕ} {g : Form d T} (h : Blocks (A \ S) l g) :
    Blocks A (fun j => if j ∈ S then 0 else l j + 1) (project S g) := by
  intro p hp hl x
  have keep (i j) : p i j ∈ S ↔ j ∈ S := by
    specialize hl i j
    by_cases h1 : p i j ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1,h2] at hl ⊢
  choose q hq hq' using fun i => splitPerm S (p i) (keep i)
  have ho : ∀ i, On (A \ S) (q i) := by
    intro i j hj
    by_cases hs : j ∈ S
    · exact hq i j hs
    rw [hq' i j hs, hp i _ (fun e => hj (mem_sdiff.mpr ⟨e,hs⟩))]
  have hl' (i j) : l (q i j) = l j := by
    by_cases hs : j ∈ S
    · rw [hq i j hs]
    rw [hq' i j hs]
    simpa [keep i j,hs] using hl i j
  have small : ∀ i, On S ((q⁻¹ * p) i) := by
    intro i j hj
    change (q i)⁻¹ (p i j) = j
    rw [← hq' i j hj ,Perm.inv_eq_iff_eq]
  have e := project_sym S g _ small (move q x)
  rw [← move_mul,← mul_assoc,mul_inv_cancel,one_mul] at e
  rw [e]
  unfold project
  congr 1
  refine sum_congr rfl fun r _ => ?_
  have dis : Disjoint S (A \ S) := disjoint_left.mpr fun _ hs hr => (mem_sdiff.mp hr).2 hs
  rw [separated dis r.property ho,h q ho hl']

/-- A nonzero product yields an invariant dual test with nonzero pairing. -/
theorem Cover.certificate {L : List (Finset T)} (c : Cover A L)
    (hn : projections L f ≠ 0) :
    ∃ l : T → ℕ, (∀ j ∈ A, l j < L.length) ∧
      ∃ g : Form d T, Blocks A l g ∧ dot g f ≠ 0 := by
  induction c generalizing f with
  | nil =>
    refine ⟨fun _ => 0, by simp,f,?_,?_⟩
    · intro p hp _ x
      exact congrArg f (funext fun i => funext fun j => congrArg (x i) (hp i j (by simp)))
    · intro e
      have hp := energy_pos (show f ≠ 0 from hn)
      rw [energy,e,Complex.zero_re] at hp
      exact lt_irrefl _ hp
  | @cons S A L _ _ ih =>
    obtain ⟨l,hl,g,hg,ne⟩ := ih (f := project S f) hn
    refine ⟨fun j => if j ∈ S then 0 else l j + 1, ?_,project S g,extend_blocks hg,?_⟩
    · intro j hj
      dsimp only
      split_ifs with hs
      · simp
      · exact Nat.succ_lt_succ (hl _ (mem_sdiff.mpr ⟨hj,hs⟩))
    · rwa [project_selfAdjoint]

/-- At each step the block length may depend on the residual slot count. -/
inductive Plan (d : ι → ℕ) : ℕ → ℕ → Prop
  | done : Plan d 0 0
  | step {a p n : ℕ} : B d a < p → Plan d (p - (a+1)) n → Plan d p (n+1)

theorem Plan.extract {p n : ℕ} (plan : Plan d p n) (ha : A.card = p)
    (hf : Diag A f) (hn : f ≠ 0) :
    ∃ L, Cover A L ∧ L.length = n ∧ projections L f ≠ 0 := by
  induction plan generalizing f A with
  | done =>
    rw [card_eq_zero.mp ha]
    exact ⟨[],.nil,rfl,hn⟩
  | @step a p n hp _ ih =>
    obtain ⟨S,hs,eq,ne⟩ := cluster hf hn a (ha.symm ▸ hp)
    have dis : Disjoint S (A \ S) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
    obtain ⟨L,hL,hc,hne⟩ := ih (A := A \ S) (by rw [card_sdiff_of_subset hs,eq,ha])
      ((hf.mono sdiff_subset).project dis) ne
    exact ⟨S::L,.cons hs hL,by simp [hc],hne⟩

theorem singletons (d : ι → ℕ) (k : ℕ) : Plan d k k := by
  induction k with
  | zero => exact .done
  | succ k ih => exact .step (a := 0) (by simp) ih

end SecantDegree
