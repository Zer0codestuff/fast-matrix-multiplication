module

public import Reed.Bound

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section

/- The stable-probe construction of Walczak (arXiv:1404.0169, Section 2).
Vertex multiplicities are realized by products of finite types. -/
namespace Reed.Probes

variable {V P : Type} [Fintype V] [Fintype P]
def Stable (H : SimpleGraph V) (s : Finset V) :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y

def hits (B : P → V → Prop) (s : Finset V) (p : P) := ∃ x ∈ s, B p x

/-- A triangle-free graph with a family of stable probes. Every stable
set meets at least as many probes as its cardinality. -/
structure System (V P : Type) [Fintype V] [Fintype P] where
  graph : SimpleGraph V
  probe : P → V → Prop
  tri : ∀ x y z, graph.Adj x y → graph.Adj x z → ¬ graph.Adj y z
  flat : ∀ p x y, probe p x → probe p y → ¬ graph.Adj x y
  count : ∀ s, Stable graph s → #s ≤ #(univ.filter (hits probe s))

namespace System
variable (S : System V P)

abbrev Next (V P : Type) := (P × V) ⊕ (P × (V ⊕ P))

def side : V ⊕ P → V ⊕ P → Prop
  | .inl x, .inl y => S.graph.Adj x y
  | .inl x, .inr p => S.probe p x
  | .inr p, .inl x => S.probe p x
  | .inr _, .inr _ => False

lemma side_tri (i j k : V ⊕ P) : S.side i j → S.side i k → ¬ S.side j k := by
  cases i <;> cases j <;> cases k <;> simp only [side] <;> intro a b d
  · exact S.tri _ _ _ a b d
  · exact S.flat _ _ _ b d a
  · exact S.flat _ _ _ a d b
  · exact d
  · exact S.flat _ _ _ a b d
  · exact b
  · exact a
  · exact a

def rel : Next V P → Next V P → Prop
  | .inl (_,x), .inl (_,y) => S.graph.Adj x y
  | .inr (p,i), .inr (q,j) => p = q ∧ S.side i j
  | _, _ => False

def nextGraph : SimpleGraph (Next V P) where
  Adj := S.rel
  symm := ⟨by
    rintro (⟨p,x⟩|⟨p,i⟩) (⟨q,y⟩|⟨q,j⟩) h
    · exact Adj.symm h
    · exact h.elim
    · exact h.elim
    · obtain ⟨e,a⟩ := h
      exact ⟨e.symm, by cases i <;> cases j <;> first | exact a | exact Adj.symm a⟩⟩
  loopless := ⟨by
    rintro (⟨p,x⟩|⟨p,i⟩) h
    · exact S.graph.loopless.irrefl x h
    · cases i with
      | inl v => exact S.graph.loopless.irrefl v h.2
      | inr => exact h.2⟩

lemma next_tri (i j k : Next V P) :
    S.nextGraph.Adj i j → S.nextGraph.Adj i k → ¬ S.nextGraph.Adj j k := by
  change S.rel i j → S.rel i k → ¬ S.rel j k
  rcases i with ⟨p,x⟩|⟨p,x⟩ <;> rcases j with ⟨q,y⟩|⟨q,y⟩ <;>
    rcases k with ⟨r,z⟩|⟨r,z⟩ <;> simp [rel]
  · exact S.tri _ _ _
  · intro _ a _ b _
    exact S.side_tri _ _ _ a b

def nextProbe (t : P × P × Bool) : Next V P → Prop
  | .inl (_,x) => S.probe t.1 x
  | .inr (p,.inl y) => p = t.1 ∧ t.2.2 = true ∧ S.probe t.2.1 y
  | .inr (p,.inr q) => p = t.1 ∧ t.2.2 = false ∧ q = t.2.1

lemma next_flat (t : P × P × Bool) (i j : Next V P) :
    S.nextProbe t i → S.nextProbe t j → ¬ S.nextGraph.Adj i j := by
  change _ → _ → ¬ S.rel i j
  rcases i with ⟨p,x⟩|⟨p,x|x⟩ <;> rcases j with ⟨q,y⟩|⟨q,y|y⟩ <;>
    simp [nextProbe,rel,side] <;> grind [flat]

def proj (s : Finset (Next V P)) : Finset V :=
  univ.filter (fun x => ∃ p, Sum.inl (p,x) ∈ s)
def copySet (s : Finset (Next V P)) (p : P) : Finset V :=
  univ.filter (fun x => Sum.inr (p,Sum.inl x) ∈ s)
def tips (s : Finset (Next V P)) (p : P) : Finset P :=
  univ.filter (fun q => Sum.inr (p,Sum.inr q) ∈ s)

omit [Fintype V] [Fintype P] in
lemma split_sum {X : Type} [Fintype X] (s : Finset X) :
    #s = ∑ x, if x ∈ s then 1 else 0 := by
  rw [← card_filter]
  simp

lemma parts (s : Finset (Next V P)) :
    #s ≤ Fintype.card P * #(proj s) + ∑ p, (#(copySet s p) + #(tips s p)) := by
  rw [split_sum, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Nat.add_le_add ?_ (le_of_eq ?_)
  · rw [← card_univ, ← sum_const_nat (f := fun _ => #(proj s)) (fun _ _ => rfl)]
    apply sum_le_sum
    intro p _
    rw [split_sum (proj s)]
    apply sum_le_sum
    intro x _
    have imp : Sum.inl (p,x) ∈ s → x ∈ proj s := fun e => mem_filter.mpr ⟨mem_univ _,p,e⟩
    split_ifs <;> grind
  · apply sum_congr rfl
    intro p _
    rw [Fintype.sum_sum_type]
    simp only [copySet,tips,card_filter]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split_ifs <;> rfl

lemma next_count (s : Finset (Next V P)) (hs : Stable S.nextGraph s) :
    #s ≤ #(univ.filter (hits S.nextProbe s)) := by
  have a : Stable S.graph (proj s) := by
    intro i hi j hj
    obtain ⟨p,hp⟩ := (mem_filter.mp hi).2
    obtain ⟨q,hq⟩ := (mem_filter.mp hj).2
    exact hs _ hp _ hq
  have b (p : P) : Stable S.graph (copySet s p) := by
    intro i hi j hj ij
    exact hs _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ⟨rfl,ij⟩
  let A := hits S.probe (proj s)
  let B := fun p => hits S.probe (copySet s p)
  calc
    _ ≤ _ := parts s
    _ ≤ Fintype.card P * #(univ.filter A) +
        ∑ p, (#(univ.filter (B p)) + #(tips s p)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (S.count _ a))
        (sum_le_sum (fun p _ => Nat.add_le_add_right (S.count _ (b p)) _))
    _ ≤ _ := by
      rw [card_filter A, mul_sum, ← sum_add_distrib, card_filter (hits S.nextProbe s),
        Fintype.sum_prod_type]
      apply sum_le_sum
      intro p _
      rw [card_filter (B p),split_sum (tips s p),← sum_add_distrib, Fintype.sum_prod_type,
        ← card_univ, ← sum_const_nat (f := fun _ => if A p then 1 else 0) (fun _ _ => rfl),
        ← sum_add_distrib]
      apply sum_le_sum
      intro q _
      rw [Fintype.sum_bool]
      have fromA : A p → ∀ u, hits S.nextProbe s (p,q,u) := by
        rintro ⟨x,hx,e⟩ u
        obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
        exact ⟨_,hi,e⟩
      have fromB : B p q → hits S.nextProbe s (p,q,true) := by
        rintro ⟨x,hx,e⟩
        exact ⟨_,(mem_filter.mp hx).2,rfl,rfl,e⟩
      have fromT : q ∈ tips s p → hits S.nextProbe s (p,q,false) :=
        fun e => ⟨_,(mem_filter.mp e).2,rfl,rfl,rfl⟩
      have excl : B p q → q ∉ tips s p := by
        rintro ⟨x,hx,e⟩ hq
        exact hs _ (mem_filter.mp hx).2 _ (mem_filter.mp hq).2 ⟨rfl,e⟩
      have t := fun h => fromA h true
      have f := fun h => fromA h false
      split_ifs <;> first | omega | grind

def step : System (Next V P) (P × P × Bool) :=
  ⟨S.nextGraph,S.nextProbe,S.next_tri,S.next_flat,S.next_count⟩

end System
end Reed.Probes
