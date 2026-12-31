module

public import Reed.Transfer

@[expose] public section

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Reed
variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {c : V → Option C}
  {h y x z j : V} {W : Finset V} {D w t k : ℕ}

def Hs (G : SimpleGraph V) (c : V → Option C) (W : Finset V) (z : V) :=
  (nbr G z).filter (free c W)
@[simp] lemma mem_Hs : h ∈ Hs G c W z ↔ G.Adj z h ∧ free c W h := by simp [Hs]

/-- Endpoints of walks of length two or three. Forcing a neighbor uses
length two. Transferring its color uses length three. -/
def near (G : SimpleGraph V) (z : V) :=
  (nbr G z).biUnion (fun i => (nbr G i).biUnion (nbr G) ∪ nbr G i)

lemma three (a : G.Adj x h) (b : G.Adj h y) (d : G.Adj y z) : z ∈ near G x :=
  mem_biUnion.mpr ⟨h, mem_nbr.mpr a, mem_union_left _ (mem_biUnion.mpr ⟨y, mem_nbr.mpr b, mem_nbr.mpr d⟩)⟩

lemma near_bound (deg : ∀ i, #(nbr G i) ≤ D) (x : V) : #(near G x) ≤ 2*D^3 := by
  refine card_biUnion_le.trans ((sumBound (n := D*D+D) ?_).trans ?_)
  · intro i _
    exact (card_union_le _ _).trans (Nat.add_le_add (card_biUnion_le.trans
      ((sumBound (fun j _ => deg j)).trans (Nat.mul_le_mul_right _ (deg i)))) (deg i))
  · refine (Nat.mul_le_mul_right _ (deg x)).trans ?_
    have e : D ≤ D*D := Nat.le_mul_self _
    nlinarith [Nat.mul_le_mul_left D e]

variable {I : Finset V}
def Far (G : SimpleGraph V) (I : Finset V) (z : V) := ∀ b ∈ I, b ∉ near G z

def pool (G : SimpleGraph V) (C : Type*) [Fintype C] (t : ℕ) (W I : Finset V) : Family V C :=
  univ.filter (fun c => Best G c ∧ (∀ b ∈ W, c b = none) ∧ ∀ b ∈ I, #(Hs G c W b) < t)

variable [Fintype C]
@[simp] lemma mem_pool : c ∈ pool G C t W I ↔ Best G c ∧ (∀ b ∈ W, c b = none) ∧
    ∀ b ∈ I, #(Hs G c W b) < t := by simp [pool]

lemma weaken {J : Finset V} (s : J ⊆ I) : pool G C t W I ⊆ pool G C t W J := by
  intro c hc
  obtain ⟨p,w,i⟩ := mem_pool.mp hc
  exact mem_pool.mpr ⟨p,w,fun _ e => i _ (s e)⟩

lemma force (far : Far G I z) (zh : G.Adj z h) (nh : h ∉ W) :
    pool G C t (insert h W) I = (pool G C t W I).filter (fun c => free c W h) := by
  ext c
  have eq : ∀ b ∈ I, Hs G c (insert h W) b = Hs G c W b := by
    intro b hb
    ext v
    by_cases e : v = h
    · subst v
      have nb : ¬ G.Adj b h := fun a => far b hb (mem_biUnion.mpr
        ⟨h, mem_nbr.mpr zh, mem_union_right _ (mem_nbr.mpr a.symm)⟩)
      simp [nb]
    simp [free,e]
  simp only [mem_pool, mem_filter, forall_mem_insert,free, nh, not_false_eq_true, and_true]
  have iff : (∀ b ∈ I, #(Hs G c (insert h W) b) < t) ↔ (∀ b ∈ I, #(Hs G c W b) < t) :=
    forall_congr' fun b => forall_congr' fun hb => by rw [eq b hb]
  rw [iff]
  tauto

lemma stays (hc : c ∈ pool G C t W I) (f : free c W h) (g : Gives G c y h)
    (a : G.Adj x h) (safe : ∀ b ∈ I, b ∈ near G x → #(Hs G c W b) + 1 < t) :
    move c h y ∈ pool G C t W I := by
  obtain ⟨p,w,i⟩ := mem_pool.mp hc
  refine mem_pool.mpr ⟨move_best p f.1 g, fun b hb => ?_, fun b hb => ?_⟩
  · have ne : b ≠ h := by rintro rfl; exact f.2 hb
    simp [move, ne, w b hb]
  · have aux : ∀ v ∈ Hs G (move c h y) W b, v ≠ y → v ∈ Hs G c W b := by
      intro v hv vy
      obtain ⟨bv,hv',vw⟩ := mem_Hs.mp hv
      refine mem_Hs.mpr ⟨bv, ?_, vw⟩
      by_cases vh : v = h
      · exact vh.symm ▸ f.1
      rwa [away vh vy] at hv'
    by_cases by' : G.Adj b y
    · have sub : Hs G (move c h y) W b ⊆ insert y (Hs G c W b) := by
        intro v hv
        exact mem_insert.mpr (or_iff_not_imp_left.mpr (aux v hv))
      exact lt_of_le_of_lt ((card_le_card sub).trans (card_insert_le _ _))
        (safe b hb (three a g.1 by'.symm))
    exact lt_of_le_of_lt (card_le_card (fun v hv => aux v hv (by
      rintro rfl
      exact by' (mem_Hs.mp hv).1))) (i b hb)

lemma back (hc : c ∈ pool G C t W I) (g : Gives G c y h) :
    y ∈ R G (move c h y) W h := by
  obtain ⟨p,w,_⟩ := mem_pool.mp hc
  exact mem_R.mpr ⟨⟨at_y g.1.ne, fun e => g.2.1 (w y e)⟩, reverse p.good g⟩

end Reed
