import PermSound
namespace M3Graph

/-- Exact row-local necessary incidence checks. In an actual station, the C
edges each consume one distinct label; an AB edge with no common C consumes
one additional label. Two triangles cannot share the same A-C pair.
The three-label station size gives the local capacity condition. -/
def rowChoiceOK (c u : Nat) (B : List Nat) (m : Nat) : Bool :=
  let js := List.range B.length
  let v := fun j => B[j]?.getD 0
  (js.all fun j => (cellChoices c u (v j)).contains (m.testBit j)) &&
  decide ((js.filter fun j => !(m.testBit j)).length≤2) &&
  decide (pop u c + (js.filter fun j => m.testBit j && pop (u &&& v j) c == 0).length≤3) &&
  ((List.range c).all fun k => decide
    ((js.filter fun j => m.testBit j && u.testBit k && (v j).testBit k).length≤1))

def rowChoices (c u : Nat) (B : List Nat) : List Nat :=
  (List.range (2^B.length)).filter (rowChoiceOK c u B)

def listChoices : List (List α) → List (List α)
  | [] => [[]]
  | a::as => a.flatMap fun x => (listChoices as).map (x::·)

theorem listChoices_complete (L : List (List α)) (xs : List α)
    (hlen : xs.length=L.length)
    (h : ∀ i : Nat, ∀ hi : i<L.length, xs[i]'(by omega) ∈ L[i]) :
    xs ∈ listChoices L := by
  induction L generalizing xs with
  | nil =>
    have he := List.length_eq_zero_iff.mp hlen
    simp [he,listChoices]
  | cons a as ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      apply List.mem_flatMap.mpr
      refine ⟨x,h 0 (by simp),?_⟩
      apply List.mem_map.mpr
      refine ⟨xs,ih xs (by simpa using hlen) ?_,rfl⟩
      intro i hi
      exact h (i+1) (by simp; omega)

def rowMaskLists (c : Nat) (A B : List Nat) : List (List Nat) :=
  listChoices (A.map fun u => rowChoices c u B)

theorem rowMaskLists_complete (c : Nat) (A B M : List Nat)
    (hlen : M.length=A.length)
    (h : ∀ i : Nat, ∀ hi : i<A.length, M[i]'(by omega)<2^B.length ∧ rowChoiceOK c A[i] B (M[i]'(by omega))=true) :
    M∈rowMaskLists c A B := by
  apply listChoices_complete (A.map fun u => rowChoices c u B) M (by simpa using hlen)
  intro i hi
  have hi' : i<A.length := by simpa using hi
  have hh := h i hi'
  simpa [rowChoices,List.mem_filter] using hh

def highAtAPruned (s : Counts) (A : List Nat) : List Graph :=
  ((hitRows s.b s.c).flatMap fun B =>
      (rowMaskLists s.c A B).map fun M => highGraph A B s.c (rowEdgeMask M B.length)).filter fun g => degreesOK s g && (g.labels s).isSome

def highCanonicalPruned (s : Counts) : List Graph :=
  (canonHitRows s.a s.c).flatMap (highAtAPruned s)

theorem highPruned_complete (s : Counts) (A B M : List Nat)
    (hA : A∈canonHitRows s.a s.c) (hB : B∈hitRows s.b s.c)
    (hm : M∈rowMaskLists s.c A B)
    (hf : degreesOK s (highGraph A B s.c (rowEdgeMask M B.length))=true)
    (hg : ((highGraph A B s.c (rowEdgeMask M B.length)).labels s).isSome=true) :
    highGraph A B s.c (rowEdgeMask M B.length)∈highCanonicalPruned s := by
  apply List.mem_flatMap.mpr
  refine ⟨A,hA,?_⟩
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨M,hm,rfl⟩⟩,by simp [hf,hg]⟩

def highCheckPruned (s : Counts) (A : List Nat) : Bool :=
  (highAtAPruned s A).all fun g => !(g.strictRemaining s)

def highCheckAllPruned (s : Counts) : Bool :=
  (canonHitRows s.a s.c).all (highCheckPruned s)

theorem highCheckAllPruned_cover (s : Counts) (g : Graph) (h : highCheckAllPruned s=true)
    (hg : g∈highCanonicalPruned s) : g.strictRemaining s=false := by
  rcases List.mem_flatMap.mp hg with ⟨A,hA,hg⟩
  have hh := List.all_eq_true.mp h A hA
  have hh' := List.all_eq_true.mp hh g hg
  simpa using hh'

end M3Graph
