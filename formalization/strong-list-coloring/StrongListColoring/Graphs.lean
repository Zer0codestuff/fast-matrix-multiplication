module
public import StrongListColoring.Padding

/-! Simple graphs, embedded degrees and divisibility when clique edges overlap. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {V W B K : Type*} [Field K] {n : ℕ}

def partitionCliques (part : V → B) : SimpleGraph V where
  Adj u v := u ≠ v ∧ part u = part v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def mappedEnds (i : V ↪ W) (e : Sym2 V) : W × W := (i (ends e).1, i (ends e).2)

variable [Fintype V]

theorem edge_adj (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    G.Adj (ends e).1 (ends e).2 := by
  rw [← G.mem_edgeSet, ends_eq]
  exact SimpleGraph.mem_edgeFinset.mp he

theorem rename_P (G : SimpleGraph V) (i : V ↪ W) :
    rename i (P K G) = graphPoly K G.edgeFinset (mappedEnds i) := by
  simp [P, graphPoly, mappedEnds]

theorem degrees_mapped (G : SimpleGraph V) (i : V ↪ W) (v : V) :
    degrees G.edgeFinset (mappedEnds i) (i v) = G.degree v := by
  rw [degrees, outDeg, inDeg, counts_apply, counts_apply, ← SimpleGraph.card_incidenceFinset_eq_degree,
    SimpleGraph.incidenceFinset_eq_filter, ← card_union_of_disjoint]
  · congr 1
    ext e
    have hm : v ∈ e ↔ v = (ends e).1 ∨ v = (ends e).2 := by
      rw [← Sym2.mem_iff, ends_eq]
    simp only [mem_union, mem_filter, mappedEnds, i.injective.eq_iff, hm, and_or_left]
  · rw [disjoint_left]
    intro e h₁ h₂
    exact (edge_adj G (mem_filter.mp h₁).1).ne
      ((i.injective (mem_filter.mp h₁).2).symm.trans (i.injective (mem_filter.mp h₂).2))

theorem degrees_outside (G : SimpleGraph V) (i : V ↪ W) (w : W) (hw : ∀ v, w ≠ i v) :
    degrees G.edgeFinset (mappedEnds i) w = 0 := by
  simp [degrees, outDeg, inDeg, counts_apply, mappedEnds, hw]

theorem union_dvd (G H : SimpleGraph V) :
    P K (G ⊔ H) ∣ P K G * P K H := by
  unfold P graphPoly
  have he (F : SimpleGraph V) (h : F = G ⊔ H) : F.edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e
    simp [h]
  rw [he _ rfl, ← prod_union_inter]
  exact dvd_mul_right _ _

def PartsFit (part : V → B) (n : ℕ) : Prop :=
  ∀ b, #{v | part v = b} ≤ n

theorem embed_parts (part : V → B) (h : PartsFit part n) :
    ∃ i : V ↪ B × Fin n, ∀ v, (i v).1 = part v := by
  have hex (b : B) : Nonempty ({v // part v = b} ↪ Fin n) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Fintype.card_subtype] using h b
  let j (b : B) := (hex b).some
  let f (v : V) : B × Fin n := (part v, j (part v) ⟨v,rfl⟩)
  have hinj : Function.Injective f := by
    intro u v huv
    have he : part u = part v := congrArg Prod.fst huv
    have aux (b : B) (a : V) (ha : part a = b) : f a = (b, j b ⟨a,ha⟩) := by subst b; rfl
    rw [aux _ u he, aux _ v rfl] at huv
    exact congrArg Subtype.val ((j _).injective (Prod.mk.inj huv).2)
  exact ⟨⟨f,hinj⟩,fun _ => rfl⟩

def injectLeft (W : Type*) (i : V ↪ B) : V ↪ B ⊕ W :=
  ⟨fun v => .inl (i v), Sum.inl_injective.comp i.injective⟩

def triEdge (W : Type*) (t : B × Fin n × Fin n) : Sym2 (Slots B W n) :=
  s(.inl (t.1,t.2.2),.inl (t.1,t.2.1))

def triFactor (K W : Type*) [Field K] (t : B × Fin n × Fin n) : MvPolynomial (Slots B W n) K :=
  D K (.inl (t.1,t.2.2)) (.inl (t.1,t.2.1))

variable [Fintype B]

def triples (B : Type*) [Fintype B] (n : ℕ) : Finset (B × Fin n × Fin n) :=
  univ.filter (fun t => t.2.1 < t.2.2)

theorem triples_prod :
    ∏ t ∈ triples B n, triFactor K W t = cliques K B W n := by
  rw [triples, prod_filter, Fintype.prod_prod_type, cliques]
  apply prod_congr rfl
  intro b _
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  have h : univ.filter (fun j => i < j) = Ioi i := by ext; simp
  rw [h]
  rfl

theorem clique_dvd (part : V → B) (i : V ↪ B × Fin n) (hi : ∀ v, (i v).1 = part v) :
    rename (injectLeft W i) (P K (partitionCliques part)) ∣ cliques K B W n := by
  let H := partitionCliques part
  let j := injectLeft W i
  have hex (e : ↥H.edgeFinset) : ∃ t ∈ triples B n, Sym2.map j e.val = triEdge W t := by
    have h := edge_adj H e.property
    let x := (ends e.val).1
    let y := (ends e.val).2
    have h₁ : (i x).1 = (i y).1 := (hi x).trans (h.2.trans (hi y).symm)
    have h₂ : (i x).2 ≠ (i y).2 := fun hh => h.1 (i.injective (Prod.ext h₁ hh))
    have hj : Sym2.map j e.val = s(j x,j y) := by
      rw [← Sym2.map_mk, show s(x,y) = e.val from ends_eq _]
    rw [hj]
    rcases lt_or_gt_of_ne h₂ with hlt | hgt
    · refine ⟨((i x).1,(i x).2,(i y).2), by simp [triples,hlt], ?_⟩
      rw [Sym2.eq_swap]
      simp only [triEdge, j, injectLeft, Function.Embedding.coeFn_mk, Prod.mk.eta, h₁]
      rw [← h₁]
    · refine ⟨((i y).1,(i y).2,(i x).2), by simp [triples,hgt], ?_⟩
      simp only [triEdge, j, injectLeft, Function.Embedding.coeFn_mk, Prod.mk.eta, ← h₁]
      rw [h₁]
  choose t ht he using hex
  have hinj : Function.Injective t := by
    intro e e' h
    apply Subtype.ext
    apply Sym2.map.injective j.injective
    rw [he, he, h]
  rw [← triples_prod, rename_P]
  refine dvd_trans ?_ (prod_dvd_prod_of_subset (univ.image t) (triples B n) (triFactor K W)
    (by intro a ha; obtain ⟨e,_,rfl⟩ := mem_image.mp ha; exact ht _))
  rw [prod_image hinj.injOn]
  change graphPoly K H.edgeFinset (mappedEnds j) ∣ _
  rw [graphPoly, ← prod_attach]
  apply prod_dvd_prod_of_dvd
  intro e _
  have hh : s(j (ends e.val).1, j (ends e.val).2) = triEdge W (t e) := by
    rw [← Sym2.map_mk, ends_eq, he]
  rw [triEdge, Sym2.eq_iff] at hh
  rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simp [mappedEnds, triFactor, D, h₁,h₂]
  · simp only [mappedEnds, triFactor, D, h₁,h₂]
    exact ⟨-1, by ring⟩

end StrongListColoring
