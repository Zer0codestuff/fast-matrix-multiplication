module
public import Tapes.Sample

/-! A dimension estimate by removing multiples of the third coordinate. -/
@[expose] public section
noncomputable section
namespace Tapes.Rect
open Finset IsLocalRing
open scoped Classical
variable {K L I J : Type} [Field K] [Field L] {O : ValuationSubring L}

namespace Sample
open Module
variable {n d : ℕ}
local notation "G" => packet K n
local notation "m" => up (packet K n)

def old (K : Type) [Field K] (n : ℕ) : (d : ℕ) → Submodule K (Piece (packet K n) d)
  | 0 => ⊥
  | _+1 => LinearMap.range (up (packet K n) c)

theorem inOld (v : Piece G d) : m c v ∈ old K n (d+1) := ⟨v,rfl⟩
theorem preserve (x : Ax) {v : Piece G d} (h : v ∈ old K n d) :
    m x v ∈ old K n (d+1) := by
  cases d with
  | zero =>
    rw [old,Submodule.mem_bot] at h
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    rw [old] at h
    obtain ⟨v,rfl⟩ := h
    rw [up_comm]
    exact inOld _

def line (x : Ax) (v : Piece G 0) : (d : ℕ) → Piece G d
  | 0 => v
  | k+1 => m x (line x v k)

theorem reach (x y : Ax) (v : Piece G 0) (h : m y v ∈ old K n 1) (d : ℕ) :
    m y (line x v d) ∈ old K n (d+1) := by
  induction d with
  | zero => exact h
  | succ k ih => rw [line,up_comm]; exact preserve x ih

def run (v : Piece G 0) : (d : ℕ) → ℕ → Piece G d
  | 0, _ => v
  | k+1, 0 => m b (run v k 0)
  | k+1, j+1 => m a (run v k j)

theorem runB (v : Piece G 0) {j : ℕ} (hj : j ≤ d) :
    m b (run v d j) = run v (d+1) j := by
  induction d generalizing j with
  | zero => have : j = 0 := by omega
            rw [this,run]
            rfl
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ i => rw [run,up_comm,ih (by omega)]
                rfl
theorem runE (v : Piece G 0) (h : m e v = 0) (j d : ℕ) : m e (run v d j) = 0 := by
  induction d generalizing j with
  | zero => exact h
  | succ k ih => cases j <;> rw [run,up_comm,ih,map_zero]

variable (K n)
def extra (d : ℕ) (u : Fin n × (Bit ⊕ Fin (d+1))) : Piece G d :=
  Sum.elim (fun i => if i = 0 then line b (p K u.1) d else line a (q K u.1) d)
    (fun j => run (r K u.1) d j.val) u.2

theorem cover (d : ℕ) (S : Submodule K (Piece G d)) (hs : old K n d ≤ S)
    (hp : ∀ l, line b (p K l) d ∈ S) (hq : ∀ l, line a (q K l) d ∈ S)
    (hr : ∀ l j, j ≤ d → run (r K l) d j ∈ S) (v : Piece G d) : v ∈ S := by
  induction d with
  | zero => exact special K S hp hq (fun l => hr l 0 le_rfl) v
  | succ d ih =>
    refine generated G S (fun x u => ?_) v
    apply ih (S.comap (m x)) (fun v hv => hs (preserve x hv)) _ _ _ u
    · intro l
      change m x _ ∈ S
      rcases casesAx x with rfl|rfl|rfl|rfl
      · apply hs
        apply reach
        rw [ap]
        exact Submodule.neg_mem _ (inOld _)
      · exact hp l
      · exact hs (inOld _)
      apply hs
      apply reach
      rw [ep]
      exact Submodule.zero_mem _
    · intro l
      change m x _ ∈ S
      rcases casesAx x with rfl|rfl|rfl|rfl
      · exact hq l
      · apply hs
        apply reach
        rw [bq]
        exact Submodule.neg_mem _ (inOld _)
      · exact hs (inOld _)
      apply hs
      apply reach
      rw [eq']
      exact Submodule.zero_mem _
    intro l j hj
    change m x _ ∈ S
    rcases casesAx x with rfl|rfl|rfl|rfl
    · simpa only [run] using hr l (j+1) (by omega)
    · rw [runB _ hj]; exact hr l j (by omega)
    · exact hs (inOld _)
    · rw [runE _ (er K l)]; exact S.zero_mem

theorem step (d : ℕ) : finrank K (Piece G d) ≤ finrank K (old K n d) + n*(d+3) := by
  let U := Submodule.span K (Set.range (extra K n d))
  let V := old K n d ⊔ U
  have h (x) : extra K n d x ∈ V := le_sup_right (a:=old K n d)
    (Submodule.subset_span (Set.mem_range_self x))
  have hv : V = ⊤ := by
    refine eq_top_iff.mpr (fun v _ => cover K n d V le_sup_left (fun l => h (l,.inl 0))
      (fun l => ?_) (fun l j hj => h (l,.inr ⟨j,by omega⟩)) v)
    simpa [extra] using h (l,.inl 1)
  have he := Submodule.finrank_add_le_finrank_add_finrank (old K n d) U
  rw [show old K n d ⊔ U = ⊤ from hv,finrank_top] at he
  refine he.trans (Nat.add_le_add_left ?_ _)
  have g : finrank K U ≤ Fintype.card (Fin n × (Bit ⊕ Fin (d+1))) :=
    finrank_range_le_card (extra K n d)
  simpa [Bit,show 2 + (d+1) = d+3 by omega] using g

theorem count (d : ℕ) : 2 * finrank K (Piece G d) ≤ n*(d+1)*(d+6) := by
  induction d with
  | zero =>
    have h := step K n 0
    rw [old,finrank_bot] at h
    omega
  | succ k ih =>
    have h := step K n (k+1)
    rw [old] at h
    have e := LinearMap.finrank_range_le (up G (d:=k) c)
    have j : n*(k+1+1)*(k+1+6) = n*(k+1)*(k+6) + 2*(n*(k+1+3)) := by ring
    rw [j]
    omega

end Sample
end Tapes.Rect
