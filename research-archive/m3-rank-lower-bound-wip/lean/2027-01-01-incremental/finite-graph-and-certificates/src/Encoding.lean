import HighPruned
namespace M3Graph

theorem packBools_bound (L : List Bool) : packBools L < 2^L.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [packed_bools_bit,List.getElem?_eq_none hi]
  rfl

private theorem uniform_flatMap_length {α β : Type*} (L : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length=n) :
    (L.flatMap f).length=L.length*n := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [h,ih,Nat.add_mul,Nat.add_comm]

private theorem uniform_flatMap_get {α β : Type*} (L : List α) (f : α → List β) (n : Nat)
    (h : ∀ x, (f x).length=n) (i j : Nat) (hi : i<L.length) (hj : j<n) :
    (L.flatMap f)[i*n+j]? = (f L[i])[j]? := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      rw [List.getElem?_append_left]
      simpa [h] using hj
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [List.getElem?_append_right]
      · have he : (i+1)*n+j-(f x).length=i*n+j := by rw [h,Nat.add_mul,Nat.one_mul]; omega
        rw [he]
        exact ih _ (by simpa using hi)
      · rw [h,Nat.add_mul,Nat.one_mul]
        omega

theorem rowEdgeMask_bit (A : List Nat) (c i j : Nat) (hi:i<A.length) (hj:j<c) :
    (rowEdgeMask A c).testBit (i*c+j) = A[i].testBit j := by
  unfold rowEdgeMask
  rw [packed_bools_bit, uniform_flatMap_get A (fun m => (List.range c).map m.testBit) c (by simp) i j hi hj]
  simp [List.getElem?_range hj]

theorem transposeRowMask_bit (A : List Nat) (c i j : Nat) (hi:i<c) (hj:j<A.length) :
    (transposeRowMask A c).testBit (i*A.length+j) = A[j].testBit i := by
  unfold transposeRowMask
  rw [packed_bools_bit,uniform_flatMap_get (List.range c) (fun i => A.map (fun m=>m.testBit i))
    A.length (by simp) i j (by simpa using hi) hj]
  simp [List.getElem?_eq_getElem hj]

theorem rowEdgeMask_bound (A : List Nat) (c : Nat) : rowEdgeMask A c < 2^(A.length*c) := by
  unfold rowEdgeMask
  have h := packBools_bound (A.flatMap fun m => (List.range c).map m.testBit)
  rw [uniform_flatMap_length _ _ c (by simp)] at h
  exact h

theorem transposeRowMask_bound (A : List Nat) (c : Nat) :
    transposeRowMask A c < 2^(c*A.length) := by
  unfold transposeRowMask
  have h := packBools_bound ((List.range c).flatMap fun j => A.map fun m => m.testBit j)
  rw [uniform_flatMap_length _ _ A.length (by simp),List.length_range] at h
  exact h

theorem highGraph_bounded (s : Counts) (A B M : List Nat)
    (hA : A.length=s.a) (hB : B.length=s.b) (hM : M.length=s.a) :
    (highGraph A B s.c (rowEdgeMask M B.length)).bounded s=true := by
  apply decide_eq_true
  unfold highGraph
  refine ⟨?_,?_,?_⟩
  · simpa [hM,hB] using rowEdgeMask_bound M B.length
  · simpa [hB] using rowEdgeMask_bound B s.c
  · simpa [hA] using transposeRowMask_bound A s.c

theorem permMask_bit (m : Nat) (p : List Nat) (j : Nat) (hj : j<p.length) :
    (permMask m p).testBit j = m.testBit p[j] := by
  simp [permMask,packed_bools_bit,List.getElem?_eq_getElem hj]

end M3Graph
