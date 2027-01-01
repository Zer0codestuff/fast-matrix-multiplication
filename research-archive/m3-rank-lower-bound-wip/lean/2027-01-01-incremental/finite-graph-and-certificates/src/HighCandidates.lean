import CandidateWords
namespace M3Graph

/-- Sorted row-support lists, generated without a permutation explosion. -/
def sortedRows (ms : List Nat) : Nat → Nat → List (List Nat)
  | 0,_ => [[]]
  | n+1,lo => (ms.filter fun m => lo ≤ m).flatMap fun m =>
      (sortedRows ms n m).map (m::·)

theorem mem_sortedRows (ms : List Nat) (n lo : Nat) (L : List Nat)
    (hlen : L.length=n) (hmem : ∀x ∈ L,x∈ms)
    (hs : L.Pairwise (· ≤ ·)) (hlo : ∀x∈L,lo≤x) :
    L ∈ sortedRows ms n lo := by
  induction n generalizing lo L with
  | zero =>
    have he := List.length_eq_zero_iff.mp hlen
    simp [he,sortedRows]
  | succ n ih =>
    cases L with
    | nil => simp at hlen
    | cons x xs =>
      have hs' := List.pairwise_cons.mp hs
      simp only [sortedRows]
      apply List.mem_flatMap.mpr
      refine ⟨x,List.mem_filter.mpr ⟨hmem x (by simp),by simpa using hlo x (by simp)⟩,?_⟩
      apply List.mem_map.mpr
      refine ⟨xs,ih x xs (by simpa using hlen) ?_ hs'.2 hs'.1,rfl⟩
      intro y hy
      exact hmem y (by simp [hy])

def hitMasks (c : Nat) : List Nat :=
  (List.range (2^c)).filter fun m => decide (c-2 ≤ pop m c ∧ pop m c ≤ 3)

def rowsOK (c : Nat) (L : List Nat) : Bool :=
  (List.range c).all (fun j => decide ((L.filter (fun m => !(m.testBit j))).length≤2)) &&
  L.all (fun m => decide ((L.filter (·==m)).length ≤ (if pop m c = c-2 then 1 else 2)))

def hitRows (n c : Nat) : List (List Nat) :=
  (sortedRows (hitMasks c) n 0).filter (rowsOK c)

theorem hitRows_complete (n c : Nat) (L : List Nat) (hl : L.length=n)
    (hm : ∀ x ∈ L, x∈hitMasks c) (hs : L.Pairwise (·≤·)) (hc : rowsOK c L = true) :
    L ∈ hitRows n c :=
  List.mem_filter.mpr ⟨mem_sortedRows _ _ _ _ hl hm hs (fun x _ => Nat.zero_le x),hc⟩

def choices : List (List Bool) → List (List Bool)
  | [] => [[]]
  | x::xs => x.flatMap fun b => (choices xs).map (b::·)

theorem choices_complete (L : List (List Bool)) (bs : List Bool)
    (hlen : bs.length=L.length) (h : ∀ i : Nat, ∀ hi : i<L.length,
      bs[i]'(by omega) ∈ L[i]) : bs ∈ choices L := by
  induction L generalizing bs with
  | nil =>
    have he := List.length_eq_zero_iff.mp hlen
    simp [he,choices]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [choices]
      apply List.mem_flatMap.mpr
      refine ⟨b,?_ ,?_⟩
      · exact h 0 (by simp)
      · apply List.mem_map.mpr
        refine ⟨bs,ih bs (by simpa using hlen) ?_,rfl⟩
        intro i hi
        exact h (i+1) (by simp; omega)

def cellChoices (c u v : Nat) : List Bool :=
  let k := pop (u &&& v) c
  if 2 ≤ k then [false]
  else if k = 1 && (pop u c == 3 || pop v c == 3) then [true]
  else [false,true]
def abChoices (c : Nat) (A B : List Nat) : List (List Bool) :=
  A.flatMap fun u => B.map fun v => cellChoices c u v
def abMasks (c : Nat) (A B : List Nat) : List Nat :=
  (choices (abChoices c A B)).map packBools

theorem abMasks_complete (c : Nat) (A B : List Nat) (m : Nat)
    (hm : m<2^(abChoices c A B).length)
    (h : ∀ i : Nat, ∀ hi : i<(abChoices c A B).length,
      m.testBit i ∈ (abChoices c A B)[i]) :
    m ∈ abMasks c A B := by
  let L := abChoices c A B
  let bs := (List.range L.length).map m.testBit
  have hb : bs.length=L.length := by simp [bs]
  change m < 2^L.length at hm
  have hh : bs ∈ choices L := by
    apply choices_complete L bs hb
    intro i hi
    simpa [bs] using h i hi
  apply List.mem_map.mpr
  refine ⟨bs,hh,?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  rw [packed_bools_bit]
  by_cases hi : i<L.length
  · simp [bs,List.getElem?_range,hi]
  · have hb' : i≥bs.length := by omega
    have hm' : m<2^i := lt_of_lt_of_le hm (Nat.pow_le_pow_of_le (by decide) (by omega))
    simp [List.getElem?_eq_none (by omega : bs.length ≤ i),Nat.testBit_lt_two_pow hm']

def rowEdgeMask (A : List Nat) (c : Nat) : Nat :=
  packBools (A.flatMap fun m => (List.range c).map m.testBit)
def transposeRowMask (A : List Nat) (c : Nat) : Nat :=
  packBools ((List.range c).flatMap fun j => A.map fun m => m.testBit j)

def highGraph (A B : List Nat) (c ab : Nat) : Graph :=
  ⟨ab,rowEdgeMask B c,transposeRowMask A c⟩

def highCandidates (s : Counts) : List Graph :=
  (hitRows s.a s.c).flatMap fun A =>
    (hitRows s.b s.c).flatMap fun B =>
      (abMasks s.c A B).map (highGraph A B s.c)

theorem highCandidates_complete (s : Counts) (A B : List Nat) (ab : Nat)
    (hA : A ∈ hitRows s.a s.c) (hB : B ∈ hitRows s.b s.c)
    (hAB : ab ∈ abMasks s.c A B) :
    highGraph A B s.c ab ∈ highCandidates s :=
  List.mem_flatMap.mpr ⟨A,hA,List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨ab,hAB,rfl⟩⟩⟩

end M3Graph

namespace M3Graph

/-- Canonicalize the first incidence bank under column permutations; row order
is already sorted.  The enumerator's output is explicitly finite. -/
def permMask (m : Nat) (p : List Nat) : Nat := packBools (p.map m.testBit)
def rowsKey (c : Nat) (L : List Nat) : Nat := L.foldl (fun z m => 2^c*z+m) 0
def permRows (p : List Nat) (L : List Nat) : List Nat :=
  (L.map fun m => permMask m p).mergeSort (· ≤ ·)
def canonHitRows (n c : Nat) : List (List Nat) :=
  (hitRows n c).filter fun A => (perms c).all fun p =>
    decide (rowsKey c A ≤ rowsKey c (permRows p A))

def degreesOK (s : Counts) (g : Graph) : Bool :=
  orient.all fun ab =>
    (vertices s ab.1).all fun i =>
      decide (((vertices s ab.2).filter fun j => !(g.edge s ab.1 i ab.2 j)).length ≤ 2)

def highAtA (s : Counts) (A : List Nat) : List Graph :=
  ((hitRows s.b s.c).flatMap fun B =>
      (abMasks s.c A B).map (highGraph A B s.c)).filter fun g =>
    degreesOK s g && (g.labels s).isSome

def highCanonical (s : Counts) : List Graph :=
  (canonHitRows s.a s.c).flatMap (highAtA s)

theorem highAtA_complete (s : Counts) (A B : List Nat) (ab : Nat)
    (hB : B ∈ hitRows s.b s.c) (hm : ab ∈ abMasks s.c A B)
    (hf : degreesOK s (highGraph A B s.c ab) = true)
    (hg : ((highGraph A B s.c ab).labels s).isSome = true) :
    highGraph A B s.c ab ∈ highAtA s A := by
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨B,hB,List.mem_map.mpr ⟨ab,hm,rfl⟩⟩,by simp [hf,hg]⟩

theorem highCanonical_complete (s : Counts) (A B : List Nat) (ab : Nat)
    (hA : A ∈ canonHitRows s.a s.c)
    (hB : B ∈ hitRows s.b s.c) (hm : ab ∈ abMasks s.c A B)
    (hf : degreesOK s (highGraph A B s.c ab) = true)
    (hg : ((highGraph A B s.c ab).labels s).isSome = true) :
    highGraph A B s.c ab ∈ highCanonical s :=
  List.mem_flatMap.mpr ⟨A,hA,highAtA_complete s A B ab hB hm hf hg⟩

theorem high_certificate (s : Counts) (A : List Nat)
    (hc : candidateWord s ((highAtA s A).map (Graph.key s)) = 0)
    (g : Graph) (hg : g ∈ highAtA s A) : acceptKey s (g.key s) = false := by
  let ks := (highAtA s A).map (Graph.key s)
  have hk : g.key s ∈ ks := List.mem_map.mpr ⟨g,hg,rfl⟩
  rcases List.mem_iff_getElem.mp hk with ⟨i,hi,he⟩
  have hh := congrArg (fun n : Nat => n.testBit i) hc
  rw [candidateWord_bit s ks i hi,he] at hh
  simpa using hh

end M3Graph
