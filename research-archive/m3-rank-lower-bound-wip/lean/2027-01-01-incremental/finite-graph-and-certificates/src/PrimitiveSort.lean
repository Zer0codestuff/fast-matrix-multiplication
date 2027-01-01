import PermSound
namespace M3Graph

/-- Primitive recursive insertion sort, used only for the tiny finite row
banks. Unlike the library implementation, kernel reduction does not have
to unfold a well-founded recursive merge routine. -/
def insertRow (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x≤y then x::y::ys else y::insertRow x ys
def sortRows : List Nat → List Nat
  | [] => []
  | x::xs => insertRow x (sortRows xs)

theorem insertRow_perm (x : Nat) (L : List Nat) : (insertRow x L).Perm (x::L) := by
  induction L with
  | nil => exact .refl _
  | cons y ys ih =>
    unfold insertRow
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem insertRow_sorted (x : Nat) (L : List Nat) (h : L.Pairwise (·≤·)) :
    (insertRow x L).Pairwise (·≤·) := by
  induction L with
  | nil => simp [insertRow]
  | cons y ys ih =>
    have h' := List.pairwise_cons.mp h
    unfold insertRow
    split
    · rename_i hx
      apply List.pairwise_cons.mpr
      refine ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with hz|hz
      · simpa [hz] using hx
      · exact hx.trans (h'.1 z hz)
    · rename_i hx
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih h'.2⟩
      intro z hz
      have hz' := (insertRow_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with hz|hz
      · subst z
        omega
      · exact h'.1 z hz

theorem sortRows_perm (L : List Nat) : (sortRows L).Perm L := by
  induction L with
  | nil => exact .refl _
  | cons x xs ih => exact (insertRow_perm x _).trans (ih.cons x)

theorem sortRows_sorted (L : List Nat) : (sortRows L).Pairwise (·≤·) := by
  induction L with
  | nil => simp [sortRows]
  | cons x xs ih => exact insertRow_sorted x _ ih

theorem sortRows_eq_mergeSort (L : List Nat) : sortRows L=L.mergeSort (·≤·) := by
  exact List.Perm.eq_of_pairwise' (sortRows_sorted L)
    (List.pairwise_mergeSort' (r:=(·≤· : Nat→Nat→Prop)) _)
    ((sortRows_perm L).trans (List.mergeSort_perm _ _).symm)

def permRowsFast (p L : List Nat) : List Nat := sortRows (L.map fun m=>permMask m p)
theorem permRows_eq_fast (p L : List Nat) : permRows p L=permRowsFast p L := by
  unfold permRows permRowsFast
  rw [sortRows_eq_mergeSort]

def canonHitRowsFast (n c : Nat) : List (List Nat) :=
  (hitRows n c).filter fun A => (perms c).all fun p =>
    decide (rowsKey c A ≤ rowsKey c (permRowsFast p A))

theorem canonHitRows_eq_fast (n c : Nat) : canonHitRows n c=canonHitRowsFast n c := by
  unfold canonHitRows canonHitRowsFast
  simp only [permRows_eq_fast]

end M3Graph
