import ReedLogFree.Basic

/-!
# Chain ends, clique lemmas (Lemmas 1 and 2), and correcting weights (Lemma 3)

Implements Sections 2 and 3 of the proof:
- Inductive chain prescriptions `Chain V k`, chain ends `K_j`, cells.
- Lemma 1: blank vertices in `K_j` form a clique (proved by direct structural induction
  on `Chain`, shifting along one step at a time).
- Lemma 2(a): `|Γ| + N ≤ w`.
- Lemma 2(b): at most `2D + w` vertices `h ∈ K_j` with color outside `J` have `c_h ≥ 1`.
- Correcting weights `g`, `G*`, `G(h)`, `T`, inequality (3), and Lemma 3.
-/

namespace ReedLogFree

section ChainEnds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A chain prescription of depth `j ≥ 1`: a root `(α_1, A_1, x)` extended by `(α_i, A_i)`. -/
inductive Chain (V : Type*) (k : ℕ) where
  | base (α : Fin k) (A : Finset V) (x : V)
  | step (prev : Chain V k) (α : Fin k) (A : Finset V)
  deriving DecidableEq

/-- Depth `j ≥ 1` of a chain prescription. -/
def Chain.depth {k : ℕ} : Chain V k → ℕ
  | .base _ _ _ => 1
  | .step prev _ _ => prev.depth + 1

/-- Set `J = {α_1, ..., α_j}` of colors used in the chain prescription. -/
def Chain.usedColors {k : ℕ} : Chain V k → Finset (Fin k)
  | .base α _ _ => {α}
  | .step prev α _ => insert α prev.usedColors

/-- Root vertex `x` of the chain. -/
def Chain.root {k : ℕ} : Chain V k → V
  | .base _ _ x => x
  | .step prev _ _ => prev.root

/-- Validity of a chain prescription: `x ∈ A_1` and the colors `α_1, ..., α_j` are distinct. -/
def Chain.Valid {k : ℕ} : Chain V k → Prop
  | .base _ A x => x ∈ A
  | .step prev α _ => prev.Valid ∧ α ∉ prev.usedColors

instance Chain.instDecidableValid {k : ℕ} (ch : Chain V k) : Decidable ch.Valid :=
  match ch with
  | .base _ A x => inferInstanceAs (Decidable (x ∈ A))
  | .step prev α _ =>
    letI : Decidable prev.Valid := prev.instDecidableValid
    inferInstanceAs (Decidable (prev.Valid ∧ α ∉ prev.usedColors))

/-- A partial coloring `φ` matches `ch` if every prescribed set `A_i` equals `colorClass φ α_i`. -/
def Chain.Matches {k : ℕ} (φ : V → Option (Fin k)) : Chain V k → Prop
  | .base α A _ => A = colorClass φ α
  | .step prev α A => prev.Matches φ ∧ A = colorClass φ α

instance Chain.instDecidableMatches {k : ℕ} (φ : V → Option (Fin k)) (ch : Chain V k) :
    Decidable (ch.Matches φ) :=
  match ch with
  | .base α A _ => inferInstanceAs (Decidable (A = colorClass φ α))
  | .step prev α A =>
    letI : Decidable (prev.Matches φ) := prev.instDecidableMatches φ
    inferInstanceAs (Decidable (prev.Matches φ ∧ A = colorClass φ α))

omit [Fintype V] [DecidableEq V] in
lemma Chain.card_usedColors {k : ℕ} {ch : Chain V k} (hval : ch.Valid) :
    ch.usedColors.card = ch.depth := by
  induction ch with
  | base _ _ _ => simp [Chain.usedColors, Chain.depth]
  | step prev α _ ih =>
    rcases hval with ⟨hvp, hα⟩
    simp [Chain.usedColors, Chain.depth, Finset.card_insert_of_notMem hα, ih hvp]

lemma Chain.matches_of_eq_on_used {k : ℕ} {ch : Chain V k} {φ φ' : V → Option (Fin k)}
    (hmatch : ch.Matches φ)
    (heq : ∀ c ∈ ch.usedColors, colorClass φ' c = colorClass φ c) :
    ch.Matches φ' := by
  induction ch with
  | base α A _ =>
    rw [Chain.Matches] at hmatch ⊢
    rw [heq α (by simp [Chain.usedColors]), hmatch]
  | step prev α A ih =>
    rcases hmatch with ⟨hmp, hA⟩
    refine ⟨ih hmp fun c hc => heq c (by simp [Chain.usedColors, hc]), ?_⟩
    rw [heq α (by simp [Chain.usedColors]), hA]

/-- The cell with label `u` relative to vertex set `A`: vertices whose unique neighbor in `A`
is `u`. -/
def cell (A : Finset V) (u : V) : Finset V :=
  Finset.univ.filter fun v => G.neighborFinset v ∩ A = {u}

@[simp] lemma mem_cell {A : Finset V} {u v : V} :
    v ∈ cell G A u ↔ G.neighborFinset v ∩ A = {u} := by
  simp [cell]

lemma cell_disjoint (A : Finset V) {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    Disjoint (cell G A u₁) (cell G A u₂) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_cell] at h1 h2
  rw [h1] at h2
  exact hne (Finset.singleton_injective h2)

lemma cell_adj {A : Finset V} {u v : V} (hv : v ∈ cell G A u) : G.Adj v u := by
  rw [mem_cell] at hv
  have hu : u ∈ G.neighborFinset v ∩ A := by rw [hv]; simp
  exact (SimpleGraph.mem_neighborFinset G v u).mp (Finset.mem_inter.mp hu).1

lemma cell_mem_A {A : Finset V} {u v : V} (hv : v ∈ cell G A u) : u ∈ A := by
  rw [mem_cell] at hv
  have hu : u ∈ G.neighborFinset v ∩ A := by rw [hv]; simp
  exact (Finset.mem_inter.mp hu).2

/-- The chain-end set `K_j` associated with a chain prescription. -/
def Chain.K {k : ℕ} : Chain V k → Finset V
  | .base _ A x => cell G A x
  | .step prev _ A => (Chain.K prev).biUnion fun u => cell G A u

lemma Chain.mem_K_step {k : ℕ} {prev : Chain V k} {α : Fin k} {A : Finset V} {v : V} :
    v ∈ (Chain.step prev α A).K G ↔ ∃ u ∈ prev.K G, v ∈ cell G A u := by
  simp [Chain.K]

/-! ### Lemma 1: Blank vertices in `K_j` form a clique -/

/-- Uncoloring `u` (of color `α`) and coloring two distinct nonadjacent blanks `h, h'` whose
unique `α`-neighbor is `u` strictly increases the colored count, contradicting maximality. -/
private lemma not_isMaxPartial_of_shared_unique_neighbor {k : ℕ} {φ : V → Option (Fin k)}
    (hmax : IsMaxPartial G k φ) {h h' u : V} {α : Fin k}
    (hne : h ≠ h') (hnadj : ¬ G.Adj h h')
    (hh : φ h = none) (hh' : φ h' = none) (hu : φ u = some α)
    (hnh : G.neighborFinset h ∩ colorClass φ α = {u})
    (hnh' : G.neighborFinset h' ∩ colorClass φ α = {u}) : False := by
  have huh : u ≠ h := by intro heq; rw [heq, hh] at hu; cases hu
  have huh' : u ≠ h' := by intro heq; rw [heq, hh'] at hu; cases hu
  let φ' : V → Option (Fin k) :=
    Function.update (Function.update (Function.update φ u none) h (some α)) h' (some α)
  have hφ'_h' : φ' h' = some α := by simp [φ']
  have hφ'_h : φ' h = some α := by simp [φ', hne]
  have hφ'_u : φ' u = none := by simp [φ', huh, huh']
  have hφ'_other : ∀ v, v ≠ u → v ≠ h → v ≠ h' → φ' v = φ v := by
    intro v hvu hvh hvh'
    simp [φ', hvu, hvh, hvh']
  have hprop : IsProperPartial G φ' := by
    intro a b hab c ha hb
    have hau : a ≠ u := by intro heq; rw [heq, hφ'_u] at ha; cases ha
    have hbu : b ≠ u := by intro heq; rw [heq, hφ'_u] at hb; cases hb
    by_cases hah' : a = h'
    · subst hah'
      rw [hφ'_h'] at ha; have hca := Option.some.inj ha; subst hca
      have hbh' : b ≠ a := hab.ne'
      have hbh : b ≠ h := fun heq => hnadj (heq ▸ hab.symm)
      rw [hφ'_other b hbu hbh hbh'] at hb
      have hbmem : b ∈ G.neighborFinset a ∩ colorClass φ α := by
        simp [SimpleGraph.mem_neighborFinset, hab, hb]
      rw [hnh'] at hbmem
      exact hbu (Finset.mem_singleton.mp hbmem)
    · by_cases hah : a = h
      · subst hah
        rw [hφ'_h] at ha; have hca := Option.some.inj ha; subst hca
        have hbh : b ≠ a := hab.ne'
        have hbh' : b ≠ h' := fun heq => hnadj (heq ▸ hab)
        rw [hφ'_other b hbu hbh hbh'] at hb
        have hbmem : b ∈ G.neighborFinset a ∩ colorClass φ α := by
          simp [SimpleGraph.mem_neighborFinset, hab, hb]
        rw [hnh] at hbmem
        exact hbu (Finset.mem_singleton.mp hbmem)
      · rw [hφ'_other a hau hah hah'] at ha
        by_cases hbh' : b = h'
        · subst hbh'
          rw [hφ'_h'] at hb; have hca := Option.some.inj hb; subst hca
          have hamem : a ∈ G.neighborFinset b ∩ colorClass φ α := by
            simp [SimpleGraph.mem_neighborFinset, hab.symm, ha]
          rw [hnh'] at hamem
          exact hau (Finset.mem_singleton.mp hamem)
        · by_cases hbh : b = h
          · subst hbh
            rw [hφ'_h] at hb; have hca := Option.some.inj hb; subst hca
            have hamem : a ∈ G.neighborFinset b ∩ colorClass φ α := by
              simp [SimpleGraph.mem_neighborFinset, hab.symm, ha]
            rw [hnh] at hamem
            exact hau (Finset.mem_singleton.mp hamem)
          · rw [hφ'_other b hbu hbh hbh'] at hb
            exact hmax.1 a b hab c ha hb
  have hcol : coloredSet φ' = insert h' (insert h ((coloredSet φ).erase u)) := by
    ext v
    by_cases hvh' : v = h'
    · subst hvh'; simp [coloredSet, hφ'_h']
    · by_cases hvh : v = h
      · subst hvh; simp [coloredSet, hφ'_h, hne]
      · by_cases hvu : v = u
        · subst hvu; simp [coloredSet, hφ'_u, huh, huh']
        · simp [coloredSet, hφ'_other v hvu hvh hvh', hvu, hvh, hvh']
  have hu_mem : u ∈ coloredSet φ := by simp [coloredSet, hu]
  have hh_not : h ∉ (coloredSet φ).erase u := by
    intro hm; have := (Finset.mem_erase.mp hm).2; simp [coloredSet, hh] at this
  have hh'_not : h' ∉ insert h ((coloredSet φ).erase u) := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm'
    · exact hne heq.symm
    · have := (Finset.mem_erase.mp hm').2; simp [coloredSet, hh'] at this
  have hcard : (coloredSet φ').card = (coloredSet φ).card + 1 := by
    rw [hcol, Finset.card_insert_of_notMem hh'_not, Finset.card_insert_of_notMem hh_not,
      Finset.card_erase_of_mem hu_mem]
    have hpos : 1 ≤ (coloredSet φ).card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
    omega
  have hle := card_coloredSet_le_maxColoredSize G hprop
  rw [hcard, hmax.2] at hle
  omega

/-- Shifting color `α` from two distinct vertices `u, u'` onto two distinct nonadjacent
blanks `h, h'` preserves maximality and leaves all other color classes untouched. -/
private lemma shift_two_to_two {k : ℕ} {φ : V → Option (Fin k)}
    (hmax : IsMaxPartial G k φ) {h h' u u' : V} {α : Fin k}
    (hne_h : h ≠ h') (hnadj_h : ¬ G.Adj h h') (hne_u : u ≠ u')
    (hh : φ h = none) (hh' : φ h' = none) (hu : φ u = some α) (hu' : φ u' = some α)
    (hnh : G.neighborFinset h ∩ colorClass φ α = {u})
    (hnh' : G.neighborFinset h' ∩ colorClass φ α = {u'}) :
    ∃ φ' : V → Option (Fin k),
      IsMaxPartial G k φ' ∧
      (∀ c, c ≠ α → colorClass φ' c = colorClass φ c) ∧
      φ' u = none ∧ φ' u' = none ∧ ¬ G.Adj u u' := by
  have huh : u ≠ h := by intro heq; rw [heq, hh] at hu; cases hu
  have huh' : u ≠ h' := by intro heq; rw [heq, hh'] at hu; cases hu
  have hu'h : u' ≠ h := by intro heq; rw [heq, hh] at hu'; cases hu'
  have hu'h' : u' ≠ h' := by intro heq; rw [heq, hh'] at hu'; cases hu'
  have hnadj_u : ¬ G.Adj u u' := fun hadj => hmax.1 u u' hadj α hu hu'
  let φ' : V → Option (Fin k) :=
    Function.update
      (Function.update (Function.update (Function.update φ u none) u' none) h (some α))
      h' (some α)
  have hφ'_h' : φ' h' = some α := by simp [φ']
  have hφ'_h : φ' h = some α := by simp [φ', hne_h]
  have hφ'_u' : φ' u' = none := by simp [φ', hu'h, hu'h']
  have hφ'_u : φ' u = none := by simp [φ', hne_u, huh, huh']
  have hφ'_other : ∀ v, v ≠ u → v ≠ u' → v ≠ h → v ≠ h' → φ' v = φ v := by
    intro v hvu hvu' hvh hvh'
    simp [φ', hvu, hvu', hvh, hvh']
  have hprop : IsProperPartial G φ' := by
    intro a b hab c ha hb
    have hau : a ≠ u := by intro heq; rw [heq, hφ'_u] at ha; cases ha
    have hau' : a ≠ u' := by intro heq; rw [heq, hφ'_u'] at ha; cases ha
    have hbu : b ≠ u := by intro heq; rw [heq, hφ'_u] at hb; cases hb
    have hbu' : b ≠ u' := by intro heq; rw [heq, hφ'_u'] at hb; cases hb
    by_cases hah' : a = h'
    · subst hah'
      rw [hφ'_h'] at ha; have hca := Option.some.inj ha; subst hca
      have hbh' : b ≠ a := hab.ne'
      have hbh : b ≠ h := fun heq => hnadj_h (heq ▸ hab.symm)
      rw [hφ'_other b hbu hbu' hbh hbh'] at hb
      have hbmem : b ∈ G.neighborFinset a ∩ colorClass φ α := by
        simp [SimpleGraph.mem_neighborFinset, hab, hb]
      rw [hnh'] at hbmem
      exact hbu' (Finset.mem_singleton.mp hbmem)
    · by_cases hah : a = h
      · subst hah
        rw [hφ'_h] at ha; have hca := Option.some.inj ha; subst hca
        have hbh : b ≠ a := hab.ne'
        have hbh' : b ≠ h' := fun heq => hnadj_h (heq ▸ hab)
        rw [hφ'_other b hbu hbu' hbh hbh'] at hb
        have hbmem : b ∈ G.neighborFinset a ∩ colorClass φ α := by
          simp [SimpleGraph.mem_neighborFinset, hab, hb]
        rw [hnh] at hbmem
        exact hbu (Finset.mem_singleton.mp hbmem)
      · rw [hφ'_other a hau hau' hah hah'] at ha
        by_cases hbh' : b = h'
        · subst hbh'
          rw [hφ'_h'] at hb; have hca := Option.some.inj hb; subst hca
          have hamem : a ∈ G.neighborFinset b ∩ colorClass φ α := by
            simp [SimpleGraph.mem_neighborFinset, hab.symm, ha]
          rw [hnh'] at hamem
          exact hau' (Finset.mem_singleton.mp hamem)
        · by_cases hbh : b = h
          · subst hbh
            rw [hφ'_h] at hb; have hca := Option.some.inj hb; subst hca
            have hamem : a ∈ G.neighborFinset b ∩ colorClass φ α := by
              simp [SimpleGraph.mem_neighborFinset, hab.symm, ha]
            rw [hnh] at hamem
            exact hau (Finset.mem_singleton.mp hamem)
          · rw [hφ'_other b hbu hbu' hbh hbh'] at hb
            exact hmax.1 a b hab c ha hb
  have hcol : coloredSet φ' = insert h' (insert h (((coloredSet φ).erase u).erase u')) := by
    ext v
    by_cases hvh' : v = h'
    · subst hvh'; simp [coloredSet, hφ'_h']
    · by_cases hvh : v = h
      · subst hvh; simp [coloredSet, hφ'_h, hne_h]
      · by_cases hvu' : v = u'
        · subst hvu'; simp [coloredSet, hφ'_u', hu'h, hu'h']
        · by_cases hvu : v = u
          · subst hvu; simp [coloredSet, hφ'_u, huh, huh', hne_u]
          · simp [coloredSet, hφ'_other v hvu hvu' hvh hvh', hvu, hvu', hvh, hvh']
  have hu_mem : u ∈ coloredSet φ := by simp [coloredSet, hu]
  have hu'_mem : u' ∈ (coloredSet φ).erase u :=
    Finset.mem_erase.mpr ⟨hne_u.symm, by simp [coloredSet, hu']⟩
  have hh_not : h ∉ ((coloredSet φ).erase u).erase u' := by
    intro hm
    have := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2
    simp [coloredSet, hh] at this
  have hh'_not : h' ∉ insert h (((coloredSet φ).erase u).erase u') := by
    intro hm
    rcases Finset.mem_insert.mp hm with heq | hm'
    · exact hne_h heq.symm
    · have := (Finset.mem_erase.mp (Finset.mem_erase.mp hm').2).2
      simp [coloredSet, hh'] at this
  have hcard : (coloredSet φ').card = (coloredSet φ).card := by
    rw [hcol, Finset.card_insert_of_notMem hh'_not, Finset.card_insert_of_notMem hh_not,
      Finset.card_erase_of_mem hu'_mem, Finset.card_erase_of_mem hu_mem]
    have h2 : 2 ≤ (coloredSet φ).card := by
      have hsub : ({u, u'} : Finset V) ⊆ coloredSet φ := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hu_mem
        · rw [Finset.mem_singleton.mp hv']; simp [coloredSet, hu']
      calc 2 = ({u, u'} : Finset V).card := (Finset.card_pair hne_u).symm
        _ ≤ (coloredSet φ).card := Finset.card_le_card hsub
    omega
  refine ⟨φ', ⟨hprop, by rw [hcard, hmax.2]⟩, ?_, hφ'_u, hφ'_u', hnadj_u⟩
  intro c hc
  ext v
  simp only [mem_colorClass]
  by_cases hvh' : v = h'
  · subst hvh'; rw [hφ'_h', hh']; simp [hc.symm]
  · by_cases hvh : v = h
    · subst hvh; rw [hφ'_h, hh]; simp [hc.symm]
    · by_cases hvu' : v = u'
      · subst hvu'; rw [hφ'_u', hu']; simp [hc.symm]
      · by_cases hvu : v = u
        · subst hvu; rw [hφ'_u, hu]; simp [hc.symm]
        · rw [hφ'_other v hvu hvu' hvh hvh']

/-- **Lemma 1.** If `φ ∈ C` matches a valid chain prescription `ch`, then the blank vertices
in `K_j` form a clique in `G`. -/
theorem lemma1_blank_clique {k : ℕ} {ch : Chain V k} (hval : ch.Valid)
    {φ : V → Option (Fin k)} (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ) :
    G.IsClique (↑(ch.K G ∩ blankSet φ) : Set V) := by
  induction ch generalizing φ with
  | base α A x =>
    intro h hh h' hh' hne
    by_contra hnadj
    simp only [Finset.mem_coe, Finset.mem_inter, Chain.K, mem_cell, mem_blankSet] at hh hh'
    rw [Chain.Matches] at hmatch
    have hx : φ x = some α := mem_colorClass.mp (hmatch ▸ hval)
    rw [hmatch] at hh hh'
    exact not_isMaxPartial_of_shared_unique_neighbor G hmax hne hnadj hh.2 hh'.2 hx hh.1 hh'.1
  | step prev α A ih =>
    rcases hval with ⟨hvp, hα⟩
    rcases hmatch with ⟨hmp, hA⟩
    intro h hh h' hh' hne
    by_contra hnadj
    simp only [Finset.mem_coe, Finset.mem_inter, Chain.mem_K_step, mem_blankSet] at hh hh'
    rcases hh.1 with ⟨u, huK, hcell⟩
    rcases hh'.1 with ⟨u', hu'K, hcell'⟩
    have hu : φ u = some α := mem_colorClass.mp (hA ▸ cell_mem_A G hcell)
    have hu' : φ u' = some α := mem_colorClass.mp (hA ▸ cell_mem_A G hcell')
    rw [mem_cell, hA] at hcell hcell'
    by_cases huu' : u = u'
    · subst huu'
      exact not_isMaxPartial_of_shared_unique_neighbor G hmax hne hnadj hh.2 hh'.2 hu hcell hcell'
    · obtain ⟨φ', hmax', hclasses, hφ'u, hφ'u', hnadj_u⟩ :=
        shift_two_to_two G hmax hne hnadj huu' hh.2 hh'.2 hu hu' hcell hcell'
      have hmp' : prev.Matches φ' :=
        Chain.matches_of_eq_on_used hmp fun c hc => hclasses c (fun heq => hα (heq ▸ hc))
      have hcl := ih hvp hmax' hmp'
      have hu_mem : u ∈ (↑(prev.K G ∩ blankSet φ') : Set V) := by
        simp [huK, hφ'u]
      have hu'_mem : u' ∈ (↑(prev.K G ∩ blankSet φ') : Set V) := by
        simp [hu'K, hφ'u']
      exact hnadj_u (hcl hu_mem hu'_mem huu')

/-- In a `(w + 1)`-clique-free graph, every finite clique has cardinality at most `w`. -/
lemma card_clique_le_of_cliqueFree {w : ℕ} (hcf : G.CliqueFree (w + 1)) {S : Finset V}
    (hcl : G.IsClique (↑S : Set V)) : S.card ≤ w := by
  by_contra hgt
  have hle : w + 1 ≤ S.card := by omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
  have hTcl : G.IsNClique (w + 1) T :=
    ⟨hcl.subset (Finset.coe_subset.mpr hTS), hTcard⟩
  exact hcf T hTcl

lemma lemma1_free_card_le_w {k w : ℕ} (hcf : G.CliqueFree (w + 1))
    {ch : Chain V k} (hval : ch.Valid) {φ : V → Option (Fin k)} (W : Finset V)
    (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ) :
    (ch.K G ∩ freeSet φ W).card ≤ w := by
  apply card_clique_le_of_cliqueFree G hcf
  exact (lemma1_blank_clique G hval hmax hmatch).subset
    (Finset.coe_subset.mpr (Finset.inter_subset_inter_left (freeSet_subset_blankSet φ W)))

/-! ### Lemma 2: Joint clique bound `|Γ| + N ≤ w` and single-recipient bound `≤ 2D + w` -/

/-- The set of free vertices `d ∈ F(φ, W)` for which `u` is a donor. -/
def recipSet {k : ℕ} (φ : V → Option (Fin k)) (W : Finset V) (u : V) : Finset V :=
  (freeSet φ W).filter fun d => IsDonor G φ d u

lemma mem_recipSet {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V} {u d : V} :
    d ∈ recipSet G φ W u ↔ d ∈ freeSet φ W ∧ IsDonor G φ d u := by
  simp [recipSet]

lemma recipSet_eq_cell_inter {k : ℕ} {φ : V → Option (Fin k)} {W : Finset V}
    {u : V} {γ : Fin k} (hu : φ u = some γ) :
    recipSet G φ W u = cell G (colorClass φ γ) u ∩ freeSet φ W := by
  ext d
  simp only [mem_recipSet, Finset.mem_inter, mem_cell, IsDonor, mem_freeSet]
  constructor
  · rintro ⟨⟨hd0, hdW⟩, _, c, hc⟩
    have huc : u ∈ G.neighborFinset d ∩ colorClass φ c := by rw [hc]; simp
    have huc' : φ u = some c := mem_colorClass.mp (Finset.mem_inter.mp huc).2
    rw [hu] at huc'
    have := Option.some.inj huc'
    subst this
    exact ⟨hc, hd0, hdW⟩
  · rintro ⟨hc, hd0, hdW⟩
    exact ⟨⟨hd0, hdW⟩, hd0, γ, hc⟩

/-- Two vertices in `K_j` of distinct colors outside `J` with distinct free recipients
must be adjacent. -/
private lemma adj_of_diff_color_diff_recip {k : ℕ} {ch : Chain V k} (hval : ch.Valid)
    {φ : V → Option (Fin k)} {W : Finset V}
    (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ)
    {u u' d d' : V} {γ γ' : Fin k}
    (huK : u ∈ ch.K G) (hu'K : u' ∈ ch.K G)
    (hγ : γ ∉ ch.usedColors) (hγ' : γ' ∉ ch.usedColors) (hγγ' : γ ≠ γ')
    (hu : φ u = some γ) (hu' : φ u' = some γ')
    (hd : d ∈ recipSet G φ W u) (hd' : d' ∈ recipSet G φ W u') (hdd' : d ≠ d') :
    G.Adj u u' := by
  have hdu : IsDonor G φ d u := (mem_recipSet G).mp hd |>.2
  have hd'u' : IsDonor G φ d' u' := (mem_recipSet G).mp hd' |>.2
  let φ₁ := transfer φ d u
  have hmax₁ : IsMaxPartial G k φ₁ := transfer_isMaxPartial G hmax hdu
  have hclass_γ' : colorClass φ₁ γ' = colorClass φ γ' :=
    colorClass_transfer_ne G hdu (by rw [hu]; simp [hγγ'])
  have hd'u'_1 : IsDonor G φ₁ d' u' := by
    have hd'u_ne : d' ≠ u := by
      intro heq; have h1 := hd'u'.1; rw [heq, hu] at h1; cases h1
    have hd'blank : φ₁ d' = none := by
      dsimp only [φ₁]
      rw [transfer_apply_other φ hdd'.symm hd'u_ne]
      exact hd'u'.1
    refine ⟨hd'blank, γ', ?_⟩
    rw [hclass_γ']
    exact hd'u'.unique_color G hu'
  let φ₂ := transfer φ₁ d' u'
  have hmax₂ : IsMaxPartial G k φ₂ := transfer_isMaxPartial G hmax₁ hd'u'_1
  have hu_ne_u' : u ≠ u' := by
    intro heq; rw [heq, hu'] at hu; exact hγγ' (Option.some.inj hu).symm
  have hu'_ne_d : u' ≠ d := by
    intro heq; rw [heq, hdu.1] at hu'; cases hu'
  have hφ₁_u' : φ₁ u' = some γ' := by
    dsimp only [φ₁]
    rw [transfer_apply_other φ hu'_ne_d hu_ne_u'.symm, hu']
  have hmatch₂ : ch.Matches φ₂ := by
    apply Chain.matches_of_eq_on_used hmatch
    intro c hc
    have hcγ : c ≠ γ := fun heq => hγ (heq ▸ hc)
    have hcγ' : c ≠ γ' := fun heq => hγ' (heq ▸ hc)
    calc colorClass φ₂ c = colorClass φ₁ c :=
          colorClass_transfer_ne G hd'u'_1 (by rw [hφ₁_u']; simp [hcγ'.symm])
      _ = colorClass φ c :=
          colorClass_transfer_ne G hdu (by rw [hu]; simp [hcγ.symm])
  have hcl := lemma1_blank_clique G hval hmax₂ hmatch₂
  have hu_blank₂ : φ₂ u = none := by
    have hu_ne_d' : u ≠ d' := by intro heq; rw [heq, hd'u'.1] at hu; cases hu
    dsimp only [φ₂]
    rw [transfer_apply_other φ₁ hu_ne_d' hu_ne_u']
    exact transfer_apply_y φ hdu.ne
  have hu'_blank₂ : φ₂ u' = none := transfer_apply_y φ₁ hd'u'_1.ne
  have hu_mem : u ∈ (↑(ch.K G ∩ blankSet φ₂) : Set V) := by simp [huK, hu_blank₂]
  have hu'_mem : u' ∈ (↑(ch.K G ∩ blankSet φ₂) : Set V) := by simp [hu'K, hu'_blank₂]
  exact hcl hu_mem hu'_mem hu_ne_u'

/-- A free vertex `b ∈ K_j` and a vertex `u ∈ K_j` of color outside `J` having a free
recipient `d ≠ b` must be adjacent. -/
private lemma adj_of_blank_and_other_recip {k : ℕ} {ch : Chain V k} (hval : ch.Valid)
    {φ : V → Option (Fin k)} {W : Finset V}
    (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ)
    {b u d : V} {γ : Fin k}
    (hbK : b ∈ ch.K G ∩ freeSet φ W) (huK : u ∈ ch.K G)
    (hγ : γ ∉ ch.usedColors) (hu : φ u = some γ)
    (hd : d ∈ recipSet G φ W u) (hdb : d ≠ b) :
    G.Adj b u := by
  have hdu : IsDonor G φ d u := (mem_recipSet G).mp hd |>.2
  let φ₁ := transfer φ d u
  have hmax₁ : IsMaxPartial G k φ₁ := transfer_isMaxPartial G hmax hdu
  have hmatch₁ : ch.Matches φ₁ := by
    apply Chain.matches_of_eq_on_used hmatch
    intro c hc
    have hcγ : c ≠ γ := fun heq => hγ (heq ▸ hc)
    exact colorClass_transfer_ne G hdu (by rw [hu]; simp [hcγ.symm])
  have hcl := lemma1_blank_clique G hval hmax₁ hmatch₁
  have hb_blank : φ b = none := (mem_freeSet.mp (Finset.mem_inter.mp hbK).2).1
  have hbu : b ≠ u := by intro heq; rw [heq, hu] at hb_blank; cases hb_blank
  have hb_blank₁ : φ₁ b = none := by
    dsimp only [φ₁]
    rw [transfer_apply_other φ hdb.symm hbu]; exact hb_blank
  have hu_blank₁ : φ₁ u = none := transfer_apply_y φ hdu.ne
  have hb_mem : b ∈ (↑(ch.K G ∩ blankSet φ₁) : Set V) := by
    simp [(Finset.mem_inter.mp hbK).1, hb_blank₁]
  have hu_mem : u ∈ (↑(ch.K G ∩ blankSet φ₁) : Set V) := by
    simp [huK, hu_blank₁]
  exact hcl hb_mem hu_mem hbu

/-- `Γ`: colors `γ ∉ J` for which some `u ∈ K_j` of color `γ` has at least two free recipients. -/
def bigColors {k : ℕ} (ch : Chain V k) (φ : V → Option (Fin k)) (W : Finset V) : Finset (Fin k) :=
  (Finset.univ \ ch.usedColors).filter fun γ =>
    ∃ u ∈ ch.K G, φ u = some γ ∧ 2 ≤ (recipSet G φ W u).card

/-- **Lemma 2(a).** `|Γ| + N ≤ w`. -/
theorem lemma2a {k w : ℕ} (hcf : G.CliqueFree (w + 1))
    {ch : Chain V k} (hval : ch.Valid) {φ : V → Option (Fin k)} (W : Finset V)
    (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ) :
    (bigColors G ch φ W).card + (ch.K G ∩ freeSet φ W).card ≤ w := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hE =>
    have h1 : bigColors G ch φ W = ∅ := by
      ext γ; simp only [bigColors, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro _ ⟨u, _⟩; exact hE.false u
    have h2 : ch.K G ∩ freeSet φ W = ∅ := Finset.eq_empty_of_isEmpty _
    rw [h1, h2]; simp
  | inr hNE =>
    have hex : ∀ γ ∈ bigColors G ch φ W,
        ∃ u ∈ ch.K G, φ u = some γ ∧ 2 ≤ (recipSet G φ W u).card := fun γ hγ =>
      (Finset.mem_filter.mp hγ).2
    let rep : Fin k → V := fun γ =>
      if hγ : γ ∈ bigColors G ch φ W then (hex γ hγ).choose else Classical.arbitrary V
    have hrep_spec : ∀ γ ∈ bigColors G ch φ W,
        rep γ ∈ ch.K G ∧ φ (rep γ) = some γ ∧ 2 ≤ (recipSet G φ W (rep γ)).card := by
      intro γ hγ
      have : rep γ = (hex γ hγ).choose := by simp [rep, hγ]
      rw [this]
      exact (hex γ hγ).choose_spec
    let R : Finset V := (bigColors G ch φ W).image rep
    let Fset : Finset V := ch.K G ∩ freeSet φ W
    have hinj : Set.InjOn rep (↑(bigColors G ch φ W) : Set (Fin k)) := by
      intro γ₁ h₁ γ₂ h₂ heq
      have hc₁ := (hrep_spec γ₁ h₁).2.1
      have hc₂ := (hrep_spec γ₂ h₂).2.1
      rw [heq] at hc₁
      rw [hc₁] at hc₂
      exact Option.some.inj hc₂
    have hRcard : R.card = (bigColors G ch φ W).card := Finset.card_image_of_injOn hinj
    have hdisj : Disjoint R Fset := by
      rw [Finset.disjoint_left]
      intro v hvR hvF
      rcases Finset.mem_image.mp hvR with ⟨γ, hγ, rfl⟩
      have hc := (hrep_spec γ hγ).2.1
      have hb := (mem_freeSet.mp (Finset.mem_inter.mp hvF).2).1
      rw [hc] at hb; cases hb
    have hcl : G.IsClique (↑(R ∪ Fset) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_union] at ha hb
      rcases ha with haR | haF <;> rcases hb with hbR | hbF
      · rcases Finset.mem_image.mp haR with ⟨γ₁, hγ₁, rfl⟩
        rcases Finset.mem_image.mp hbR with ⟨γ₂, hγ₂, rfl⟩
        have hγγ : γ₁ ≠ γ₂ := fun heq => hab (by rw [heq])
        obtain ⟨u₁K, hu₁, hcard₁⟩ := hrep_spec γ₁ hγ₁
        obtain ⟨u₂K, hu₂, hcard₂⟩ := hrep_spec γ₂ hγ₂
        obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (by omega : 0 < (recipSet G φ W (rep γ₁)).card)
        obtain ⟨d₂, hd₂, hd₂_ne⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (recipSet G φ W (rep γ₂)).card) d₁
        exact adj_of_diff_color_diff_recip G hval hmax hmatch u₁K u₂K
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ₁).1).2
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ₂).1).2
          hγγ hu₁ hu₂ hd₁ hd₂ hd₂_ne.symm
      · rcases Finset.mem_image.mp haR with ⟨γ, hγ, rfl⟩
        obtain ⟨uK, hu, hcard⟩ := hrep_spec γ hγ
        obtain ⟨d, hd, hdb⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (recipSet G φ W (rep γ)).card) b
        exact (adj_of_blank_and_other_recip G hval hmax hmatch hbF uK
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2 hu hd hdb).symm
      · rcases Finset.mem_image.mp hbR with ⟨γ, hγ, rfl⟩
        obtain ⟨uK, hu, hcard⟩ := hrep_spec γ hγ
        obtain ⟨d, hd, hda⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (recipSet G φ W (rep γ)).card) a
        exact adj_of_blank_and_other_recip G hval hmax hmatch haF uK
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hγ).1).2 hu hd hda
      · exact (lemma1_blank_clique G hval hmax hmatch)
          (Finset.mem_coe.mpr (Finset.inter_subset_inter_left (freeSet_subset_blankSet φ W) haF))
          (Finset.mem_coe.mpr (Finset.inter_subset_inter_left (freeSet_subset_blankSet φ W) hbF))
          hab
    have hle := card_clique_le_of_cliqueFree G hcf hcl
    rw [Finset.card_union_of_disjoint hdisj, hRcard] at hle
    exact hle

/-- **Lemma 2(b).** At most `2D + w` vertices `u ∈ K_j` with color outside `J` have `c_u ≥ 1`. -/
theorem lemma2b {k D w : ℕ} (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) {ch : Chain V k} (hval : ch.Valid)
    {φ : V → Option (Fin k)} (W : Finset V)
    (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ) :
    ((ch.K G).filter fun u =>
      ∃ γ : Fin k, γ ∉ ch.usedColors ∧ φ u = some γ ∧ 1 ≤ (recipSet G φ W u).card).card ≤
      2 * D + w := by
  classical
  set S := (ch.K G).filter fun u =>
    ∃ γ : Fin k, γ ∉ ch.usedColors ∧ φ u = some γ ∧ 1 ≤ (recipSet G φ W u).card
  by_cases hS : S.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hS
    have hu₀K : u₀ ∈ ch.K G := (Finset.mem_filter.mp hu₀).1
    obtain ⟨γ₀, hγ₀, hφu₀, hc₀⟩ := (Finset.mem_filter.mp hu₀).2
    obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (by omega : 0 < (recipSet G φ W u₀).card)
    let S_same := S.filter fun u => φ u = some γ₀
    let S_other := S.filter fun u => φ u ≠ some γ₀
    have hpart : S.card = S_same.card + S_other.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [S_same, S_other, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    -- Same color γ₀: at most w vertices (disjoint recipients in K_{j+1}(γ₀) ∩ F)
    have hsame_le : S_same.card ≤ w := by
      have hex_rec : ∀ u ∈ S_same, ∃ d, d ∈ recipSet G φ W u := by
        intro u hu
        obtain ⟨_, _, _, hc⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        exact Finset.card_pos.mp (by omega)
      let f : V → V := fun u =>
        if hu : u ∈ S_same then (hex_rec u hu).choose else u₀
      have hf_spec : ∀ u (hu : u ∈ S_same), f u ∈ recipSet G φ W u := by
        intro u hu
        have : f u = (hex_rec u hu).choose := by simp [f, hu]
        rw [this]
        exact (hex_rec u hu).choose_spec
      have hf_mem : ∀ u ∈ S_same, f u ∈ (Chain.step ch γ₀ (colorClass φ γ₀)).K G ∩ freeSet φ W := by
        intro u hu
        have hd : f u ∈ recipSet G φ W u := hf_spec u hu
        have hu_col : φ u = some γ₀ := (Finset.mem_filter.mp hu).2
        have huK : u ∈ ch.K G := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        rw [recipSet_eq_cell_inter G hu_col, Finset.mem_inter] at hd
        exact Finset.mem_inter.mpr ⟨(Chain.mem_K_step G).mpr ⟨u, huK, hd.1⟩, hd.2⟩
      have hf_inj : Set.InjOn f (↑S_same : Set V) := by
        intro u₁ h₁ u₂ h₂ heq
        have hd₁ : f u₁ ∈ recipSet G φ W u₁ := hf_spec u₁ h₁
        have hd₂ : f u₂ ∈ recipSet G φ W u₂ := hf_spec u₂ h₂
        rw [recipSet_eq_cell_inter G (Finset.mem_filter.mp h₁).2, Finset.mem_inter] at hd₁
        rw [recipSet_eq_cell_inter G (Finset.mem_filter.mp h₂).2, Finset.mem_inter] at hd₂
        rw [heq] at hd₁
        by_contra hne
        exact Finset.disjoint_left.mp (cell_disjoint G (colorClass φ γ₀) hne) hd₁.1 hd₂.1
      have hcard_le : S_same.card ≤ ((Chain.step ch γ₀ (colorClass φ γ₀)).K G ∩ freeSet φ W).card := by
        rw [← Finset.card_image_of_injOn hf_inj]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
      have hval_step : (Chain.step ch γ₀ (colorClass φ γ₀)).Valid := ⟨hval, hγ₀⟩
      have hmatch_step : (Chain.step ch γ₀ (colorClass φ γ₀)).Matches φ := ⟨hmatch, rfl⟩
      exact hcard_le.trans (lemma1_free_card_le_w G hcf hval_step W hmax hmatch_step)
    -- Other colors: every u ∈ S_other is adjacent to u₀ or d₀
    have hother_sub : S_other ⊆ G.neighborFinset u₀ ∪ G.neighborFinset d₀ := by
      intro u hu
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hune : φ u ≠ some γ₀ := (Finset.mem_filter.mp hu).2
      have huK : u ∈ ch.K G := (Finset.mem_filter.mp huS).1
      obtain ⟨γ, hγ, hφu, hcu⟩ := (Finset.mem_filter.mp huS).2
      have hγγ₀ : γ ≠ γ₀ := fun heq => hune (heq ▸ hφu)
      by_cases hother : ∃ d ∈ recipSet G φ W u, d ≠ d₀
      · obtain ⟨d, hd, hdd₀⟩ := hother
        have hadj := adj_of_diff_color_diff_recip G hval hmax hmatch huK hu₀K hγ hγ₀
          hγγ₀ hφu hφu₀ hd hd₀ hdd₀
        exact Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G u₀ u).mpr hadj.symm)
      · push Not at hother
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (recipSet G φ W u).card)
        have hdeq : d = d₀ := hother d hd
        subst hdeq
        have hdon : IsDonor G φ d u := ((mem_recipSet G).mp hd).2
        exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G d u).mpr hdon.adj)
    have hother_le : S_other.card ≤ 2 * D := by
      calc S_other.card
          ≤ (G.neighborFinset u₀ ∪ G.neighborFinset d₀).card := Finset.card_le_card hother_sub
        _ ≤ (G.neighborFinset u₀).card + (G.neighborFinset d₀).card := Finset.card_union_le _ _
        _ ≤ D + D := Nat.add_le_add (hD u₀) (hD d₀)
        _ = 2 * D := by omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty]
    omega

/-! ### Section 3: Correcting weights and Lemma 3 -/

/-- Correcting weight `g(n)`: `0` for `n ≤ 1`, `3/4` for `n = 2`, `7/8` for `n ∈ {3, 4}`,
and `1` for `n ≥ 5`. -/
noncomputable def gWeight (n : ℕ) : ℝ :=
  if n ≤ 1 then 0 else if n = 2 then 3 / 4 else if n ≤ 4 then 7 / 8 else 1

/-- Deficit `u(n) = 1 - g(n)`. -/
noncomputable def uWeight (n : ℕ) : ℝ := 1 - gWeight n

lemma gWeight_nonneg (n : ℕ) : 0 ≤ gWeight n := by
  unfold gWeight; split_ifs <;> norm_num

lemma gWeight_le_one (n : ℕ) : gWeight n ≤ 1 := by
  unfold gWeight; split_ifs <;> norm_num

lemma gWeight_mono {a b : ℕ} (h : a ≤ b) : gWeight a ≤ gWeight b := by
  unfold gWeight
  split_ifs <;> norm_num
  all_goals omega

lemma uWeight_nonneg (n : ℕ) : 0 ≤ uWeight n := by
  unfold uWeight; linarith [gWeight_le_one n]

lemma uWeight_le_one (n : ℕ) : uWeight n ≤ 1 := by
  unfold uWeight; linarith [gWeight_nonneg n]

lemma uWeight_anti {a b : ℕ} (h : a ≤ b) : uWeight b ≤ uWeight a := by
  unfold uWeight; linarith [gWeight_mono h]

/-- `n_i(F)`: number of vertices in `K_i ∩ F` lying in a cell containing at least two members of `F`. -/
def doubled (K A F : Finset V) : ℕ :=
  ∑ u ∈ K, if 2 ≤ (cell G A u ∩ F).card then (cell G A u ∩ F).card else 0

lemma doubled_erase_le (K A F : Finset V) (h : V) :
    doubled G K A (F.erase h) ≤ doubled G K A F := by
  apply Finset.sum_le_sum
  intro u _
  have hle : (cell G A u ∩ F.erase h).card ≤ (cell G A u ∩ F).card :=
    Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset h F))
  split_ifs <;> omega

/-- `G*(F) = ∏_{i=2..j} g(n_i(F))`. -/
noncomputable def Chain.Gstar {k : ℕ} : Chain V k → Finset V → ℝ
  | .base _ _ _, _ => 1
  | .step prev _ A, F => Chain.Gstar prev F * gWeight (doubled G (prev.K G) A F)

/-- `G(h) = ∏_{i=2..j} g(n_i(F \ {h}))`. -/
noncomputable def Chain.Gval {k : ℕ} (ch : Chain V k) (F : Finset V) (h : V) : ℝ :=
  ch.Gstar G (F.erase h)

/-- `T = ∑_{h ∈ K_j ∩ F} G(h)`. -/
noncomputable def Chain.Tval {k : ℕ} (ch : Chain V k) (F : Finset V) : ℝ :=
  ∑ h ∈ ch.K G ∩ F, ch.Gval G F h

lemma Chain.Gstar_nonneg {k : ℕ} (ch : Chain V k) (F : Finset V) : 0 ≤ ch.Gstar G F := by
  induction ch with
  | base _ _ _ => simp [Chain.Gstar]
  | step prev _ A ih => exact mul_nonneg ih (gWeight_nonneg _)

lemma Chain.Gstar_le_one {k : ℕ} (ch : Chain V k) (F : Finset V) : ch.Gstar G F ≤ 1 := by
  induction ch with
  | base _ _ _ => simp [Chain.Gstar]
  | step prev _ A ih =>
    calc prev.Gstar G F * gWeight (doubled G (prev.K G) A F)
        ≤ 1 * 1 := mul_le_mul ih (gWeight_le_one _) (gWeight_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma Chain.Gval_nonneg {k : ℕ} (ch : Chain V k) (F : Finset V) (h : V) : 0 ≤ ch.Gval G F h :=
  ch.Gstar_nonneg G (F.erase h)

lemma Chain.Gval_le_Gstar {k : ℕ} (ch : Chain V k) (F : Finset V) (h : V) :
    ch.Gval G F h ≤ ch.Gstar G F := by
  induction ch with
  | base _ _ _ => simp [Chain.Gval, Chain.Gstar]
  | step prev _ A ih =>
    exact mul_le_mul ih (gWeight_mono (doubled_erase_le G _ _ _ _))
      (gWeight_nonneg _) (prev.Gstar_nonneg G F)

lemma Chain.Tval_nonneg {k : ℕ} (ch : Chain V k) (F : Finset V) : 0 ≤ ch.Tval G F :=
  Finset.sum_nonneg fun h _ => ch.Gval_nonneg G F h

lemma Chain.Tval_le_card_mul_Gstar {k : ℕ} (ch : Chain V k) (F : Finset V) :
    ch.Tval G F ≤ ((ch.K G ∩ F).card : ℝ) * ch.Gstar G F := by
  calc ch.Tval G F
      = ∑ h ∈ ch.K G ∩ F, ch.Gval G F h := rfl
    _ ≤ ∑ _h ∈ ch.K G ∩ F, ch.Gstar G F := Finset.sum_le_sum fun h _ => ch.Gval_le_Gstar G F h
    _ = ((ch.K G ∩ F).card : ℝ) * ch.Gstar G F := by simp

/-- The set of vertices in `K_{j+1} ∩ F` lying in cells with at least two free vertices. -/
def bigCellVerts (K A F : Finset V) : Finset V :=
  K.biUnion fun u => if 2 ≤ (cell G A u ∩ F).card then cell G A u ∩ F else ∅

lemma card_bigCellVerts (K A F : Finset V) :
    (bigCellVerts G K A F).card = doubled G K A F := by
  unfold bigCellVerts doubled
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u _
    split_ifs <;> simp
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    split_ifs <;> try simp
    exact (cell_disjoint G A hne).mono Finset.inter_subset_left Finset.inter_subset_left

/-- Removing a vertex `d` from a cell of size `c ≥ 2` drops `doubled` by 1 (if `c ≥ 3`)
or by 2 (if `c = 2`). -/
lemma doubled_erase_of_mem_cell (K A F : Finset V) {u d : V}
    (hu : u ∈ K) (hd : d ∈ cell G A u ∩ F) (hc : 2 ≤ (cell G A u ∩ F).card) :
    doubled G K A (F.erase d) =
      doubled G K A F - (if (cell G A u ∩ F).card = 2 then 2 else 1) := by
  have hother : ∀ v ∈ K, v ≠ u → cell G A v ∩ F.erase d = cell G A v ∩ F := by
    intro v _ hvu
    have hnot : d ∉ cell G A v :=
      Finset.disjoint_left.mp (cell_disjoint G A hvu.symm) (Finset.mem_inter.mp hd).1
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨hx1, _, hx2⟩; exact ⟨hx1, hx2⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨hx1, fun hxd => hnot (hxd ▸ hx1), hx2⟩
  have hself : cell G A u ∩ F.erase d = (cell G A u ∩ F).erase d := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  have hself_card : (cell G A u ∩ F.erase d).card = (cell G A u ∩ F).card - 1 := by
    rw [hself, Finset.card_erase_of_mem hd]
  unfold doubled
  rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ hu]
  have hrest : ∑ x ∈ K.erase u,
      (if 2 ≤ (cell G A x ∩ F.erase d).card then (cell G A x ∩ F.erase d).card else 0) =
      ∑ x ∈ K.erase u, (if 2 ≤ (cell G A x ∩ F).card then (cell G A x ∩ F).card else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hother x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1]
  rw [hrest, hself_card]
  split_ifs <;> omega

/-- A sum of terms that are either `0` or `≥ 2` can never equal `1`. -/
private lemma sum_ge_two_ne_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i = 0 ∨ 2 ≤ f i) : ∑ i ∈ s, f i ≠ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases hfa with h0 | h2 <;> omega

/-- **Inequality (3).** `∑_{d ∈ S₂} u(n_{j+1}(F \ {d})) ≤ 8 u(n) + 3/4`. -/
lemma ineq3 (K A F : Finset V) :
    ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d)) ≤
      8 * uWeight (doubled G K A F) + 3 / 4 := by
  set n := doubled G K A F
  have hcard : (bigCellVerts G K A F).card = n := card_bigCellVerts G K A F
  have hne1 : n ≠ 1 := by
    apply sum_ge_two_ne_one
    intro u _; split_ifs with h <;> [exact Or.inr h; exact Or.inl rfl]
  have hdrop : ∀ d ∈ bigCellVerts G K A F,
      n - 2 ≤ doubled G K A (F.erase d) ∧
      (n = 3 → doubled G K A (F.erase d) = 2) := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨u, huK, hdu⟩
    split_ifs at hdu with hc
    · have heq := doubled_erase_of_mem_cell G K A F huK hdu hc
      constructor
      · rw [heq]; split_ifs <;> omega
      · intro hn3
        have hc_ne2 : (cell G A u ∩ F).card ≠ 2 := by
          intro hc2
          have hsum : n = (cell G A u ∩ F).card +
              ∑ x ∈ K.erase u,
                (if 2 ≤ (cell G A x ∩ F).card then (cell G A x ∩ F).card else 0) := by
            show doubled G K A F = _
            unfold doubled
            rw [← Finset.add_sum_erase _ _ huK, if_pos hc]
          have hrest_eq1 :
              ∑ x ∈ K.erase u,
                (if 2 ≤ (cell G A x ∩ F).card then (cell G A x ∩ F).card else 0) = 1 := by
            omega
          exact sum_ge_two_ne_one (K.erase u) _
            (fun x _ => by split_ifs with hx <;> [exact Or.inr hx; exact Or.inl rfl]) hrest_eq1
        rw [heq, if_neg hc_ne2]; omega
    · exact (Finset.notMem_empty d hdu).elim
  by_cases hn0 : n = 0
  · have hemp : bigCellVerts G K A F = ∅ := Finset.card_eq_zero.mp (hcard.trans hn0)
    rw [hemp, Finset.sum_empty, hn0]
    unfold uWeight gWeight; norm_num
  by_cases hn2 : n = 2
  · calc ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d))
        ≤ ∑ _d ∈ bigCellVerts G K A F, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ => uWeight_le_one _
      _ = (n : ℝ) := by simp [hcard]
      _ ≤ 8 * uWeight n + 3 / 4 := by rw [hn2]; unfold uWeight gWeight; norm_num
  by_cases hn3 : n = 3
  · calc ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d))
        = ∑ _d ∈ bigCellVerts G K A F, uWeight 2 := by
          apply Finset.sum_congr rfl
          intro d hd; rw [(hdrop d hd).2 hn3]
      _ = (n : ℝ) * uWeight 2 := by simp [hcard]
      _ ≤ 8 * uWeight n + 3 / 4 := by rw [hn3]; unfold uWeight gWeight; norm_num
  by_cases hn4 : n = 4
  · calc ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d))
        ≤ ∑ _d ∈ bigCellVerts G K A F, uWeight 2 := by
          apply Finset.sum_le_sum
          intro d hd; exact uWeight_anti (by have := (hdrop d hd).1; omega)
      _ = (n : ℝ) * uWeight 2 := by simp [hcard]
      _ ≤ 8 * uWeight n + 3 / 4 := by rw [hn4]; unfold uWeight gWeight; norm_num
  by_cases hn5 : n = 5
  · calc ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d))
        ≤ ∑ _d ∈ bigCellVerts G K A F, uWeight 3 := by
          apply Finset.sum_le_sum
          intro d hd; exact uWeight_anti (by have := (hdrop d hd).1; omega)
      _ = (n : ℝ) * uWeight 3 := by simp [hcard]
      _ ≤ 8 * uWeight n + 3 / 4 := by rw [hn5]; unfold uWeight gWeight; norm_num
  by_cases hn6 : n = 6
  · calc ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d))
        ≤ ∑ _d ∈ bigCellVerts G K A F, uWeight 4 := by
          apply Finset.sum_le_sum
          intro d hd; exact uWeight_anti (by have := (hdrop d hd).1; omega)
      _ = (n : ℝ) * uWeight 4 := by simp [hcard]
      _ ≤ 8 * uWeight n + 3 / 4 := by rw [hn6]; unfold uWeight gWeight; norm_num
  · have hn7 : 7 ≤ n := by omega
    calc ∑ d ∈ bigCellVerts G K A F, uWeight (doubled G K A (F.erase d))
        ≤ ∑ _d ∈ bigCellVerts G K A F, uWeight 5 := by
          apply Finset.sum_le_sum
          intro d hd; exact uWeight_anti (by have := (hdrop d hd).1; omega)
      _ = (n : ℝ) * uWeight 5 := by simp [hcard]
      _ ≤ 8 * uWeight n + 3 / 4 := by
          have hu5 : uWeight 5 = 0 := by unfold uWeight gWeight; norm_num
          rw [hu5, mul_zero]
          linarith [uWeight_nonneg n]

/-- **Lemma 3.** One-step weight inequality for a fixed coloring `φ` and chain prescription `ch`. -/
theorem lemma3 {k D w : ℕ} (hwD : w ≤ D) (hD : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcf : G.CliqueFree (w + 1)) {ch : Chain V k} (hval : ch.Valid)
    {φ : V → Option (Fin k)} (W : Finset V)
    (hmax : IsMaxPartial G k φ) (hmatch : ch.Matches φ)
    {m' : ℝ} (hm' : 8 ≤ m') :
    ∑ γ ∈ Finset.univ \ ch.usedColors,
      ∑ d ∈ (Chain.step ch γ (colorClass φ γ)).K G ∩ freeSet φ W, ch.Gval G (freeSet φ W) d
    ≤ ((w : ℝ) - (ch.K G ∩ freeSet φ W).card) * (m' + 3 / 4) * ch.Gstar G (freeSet φ W)
      + 3 * (D : ℝ) * ch.Gstar G (freeSet φ W)
      + ∑ γ ∈ Finset.univ \ ch.usedColors,
          ((Chain.step ch γ (colorClass φ γ)).Tval G (freeSet φ W)
            - m' * (Chain.step ch γ (colorClass φ γ)).Gstar G (freeSet φ W)) := by
  set F := freeSet φ W
  set Gs := ch.Gstar G F
  have hGs_nn : 0 ≤ Gs := ch.Gstar_nonneg G F
  -- Split each color γ into single-free-vertex cells and big (≥ 2) cells
  let singleVerts : Fin k → Finset V := fun γ =>
    (ch.K G).biUnion fun u =>
      if (cell G (colorClass φ γ) u ∩ F).card = 1 then cell G (colorClass φ γ) u ∩ F else ∅
  have hsplit_set : ∀ γ : Fin k,
      (Chain.step ch γ (colorClass φ γ)).K G ∩ F =
        singleVerts γ ∪ bigCellVerts G (ch.K G) (colorClass φ γ) F := by
    intro γ
    ext d
    simp only [Finset.mem_inter, Chain.mem_K_step, Finset.mem_union, singleVerts, bigCellVerts,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨u, huK, hcell⟩, hdF⟩
      have hpos : 1 ≤ (cell G (colorClass φ γ) u ∩ F).card :=
        Finset.one_le_card.mpr ⟨d, Finset.mem_inter.mpr ⟨hcell, hdF⟩⟩
      by_cases h1 : (cell G (colorClass φ γ) u ∩ F).card = 1
      · exact Or.inl ⟨u, huK, by rw [if_pos h1]; exact Finset.mem_inter.mpr ⟨hcell, hdF⟩⟩
      · have h2 : 2 ≤ (cell G (colorClass φ γ) u ∩ F).card := by omega
        exact Or.inr ⟨u, huK, by rw [if_pos h2]; exact Finset.mem_inter.mpr ⟨hcell, hdF⟩⟩
    · rintro (⟨u, huK, hd⟩ | ⟨u, huK, hd⟩)
      · split_ifs at hd
        · exact ⟨⟨u, huK, (Finset.mem_inter.mp hd).1⟩, (Finset.mem_inter.mp hd).2⟩
        · exact (Finset.notMem_empty d hd).elim
      · split_ifs at hd
        · exact ⟨⟨u, huK, (Finset.mem_inter.mp hd).1⟩, (Finset.mem_inter.mp hd).2⟩
        · exact (Finset.notMem_empty d hd).elim
  have hsplit_disj : ∀ γ : Fin k,
      Disjoint (singleVerts γ) (bigCellVerts G (ch.K G) (colorClass φ γ) F) := by
    intro γ
    rw [Finset.disjoint_left]
    intro d h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨u₁, _, hd₁⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨u₂, _, hd₂⟩
    split_ifs at hd₁ with hc₁
    · split_ifs at hd₂ with hc₂
      · have hu_eq : u₁ = u₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (cell_disjoint G (colorClass φ γ) hne)
            (Finset.mem_inter.mp hd₁).1 (Finset.mem_inter.mp hd₂).1
        subst hu_eq; omega
      · exact Finset.notMem_empty d hd₂
    · exact Finset.notMem_empty d hd₁
  have hsplit_sum :
      ∑ γ ∈ Finset.univ \ ch.usedColors,
        ∑ d ∈ (Chain.step ch γ (colorClass φ γ)).K G ∩ F, ch.Gval G F d =
      (∑ γ ∈ Finset.univ \ ch.usedColors, ∑ d ∈ singleVerts γ, ch.Gval G F d) +
      (∑ γ ∈ Finset.univ \ ch.usedColors,
        ∑ d ∈ bigCellVerts G (ch.K G) (colorClass φ γ) F, ch.Gval G F d) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hsplit_set γ, Finset.sum_union (hsplit_disj γ)]
  -- Part 1: single cells bounded by (2D + w) G* ≤ 3D G*
  have hpart1 :
      ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ d ∈ singleVerts γ, ch.Gval G F d ≤
        3 * (D : ℝ) * Gs := by
    have hcard_single :
        ∑ γ ∈ Finset.univ \ ch.usedColors, (singleVerts γ).card ≤ 2 * D + w := by
      let U : Finset V := (ch.K G).filter fun u =>
        ∃ γ : Fin k, γ ∉ ch.usedColors ∧ φ u = some γ ∧ 1 ≤ (recipSet G φ W u).card
      have hle_U : ∑ γ ∈ Finset.univ \ ch.usedColors, (singleVerts γ).card ≤ U.card := by
        have hstep : ∀ γ ∈ Finset.univ \ ch.usedColors,
            (singleVerts γ).card ≤ (U.filter fun u => φ u = some γ).card := by
          intro γ hγ
          have hγ_not : γ ∉ ch.usedColors := (Finset.mem_sdiff.mp hγ).2
          unfold singleVerts
          rw [Finset.card_biUnion]
          · calc ∑ u ∈ ch.K G,
                (if (cell G (colorClass φ γ) u ∩ F).card = 1
                  then cell G (colorClass φ γ) u ∩ F else ∅).card
                = ∑ u ∈ (ch.K G).filter (fun u => (cell G (colorClass φ γ) u ∩ F).card = 1), 1 := by
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl
                  intro u _; split_ifs with h <;> simp [h]
              _ = ((ch.K G).filter (fun u => (cell G (colorClass φ γ) u ∩ F).card = 1)).card := by
                  simp
              _ ≤ (U.filter fun u => φ u = some γ).card := by
                  apply Finset.card_le_card
                  intro u hu
                  rcases Finset.mem_filter.mp hu with ⟨huK, hcard1⟩
                  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (cell G (colorClass φ γ) u ∩ F).card)
                  have hu_col : φ u = some γ :=
                    mem_colorClass.mp (cell_mem_A G (Finset.mem_inter.mp hd).1)
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_filter.mpr ⟨huK, γ, hγ_not, hu_col, ?_⟩, hu_col⟩
                  rw [recipSet_eq_cell_inter G hu_col]
                  change 1 ≤ (cell G (colorClass φ γ) u ∩ F).card
                  omega
          · intro u₁ _ u₂ _ hne
            dsimp only [Function.onFun]
            split_ifs <;> try simp
            exact (cell_disjoint G (colorClass φ γ) hne).mono
              Finset.inter_subset_left Finset.inter_subset_left
        calc ∑ γ ∈ Finset.univ \ ch.usedColors, (singleVerts γ).card
            ≤ ∑ γ ∈ Finset.univ \ ch.usedColors, (U.filter fun u => φ u = some γ).card :=
              Finset.sum_le_sum hstep
          _ = ((Finset.univ \ ch.usedColors).biUnion fun γ => U.filter fun u => φ u = some γ).card := by
              rw [Finset.card_biUnion]
              intro γ₁ _ γ₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro u h1 h2
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              rw [e1] at e2
              exact hne (Option.some.inj e2)
          _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
      exact hle_U.trans (lemma2b G hD hcf hval W hmax hmatch)
    calc ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ d ∈ singleVerts γ, ch.Gval G F d
        ≤ ∑ γ ∈ Finset.univ \ ch.usedColors, ∑ _d ∈ singleVerts γ, Gs := by
          apply Finset.sum_le_sum; intro γ _
          exact Finset.sum_le_sum fun d _ => ch.Gval_le_Gstar G F d
      _ = ((∑ γ ∈ Finset.univ \ ch.usedColors, (singleVerts γ).card : ℕ) : ℝ) * Gs := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.sum_mul]
          push_cast
          rfl
      _ ≤ ((2 * D + w : ℕ) : ℝ) * Gs := by
          apply mul_le_mul_of_nonneg_right _ hGs_nn
          exact_mod_cast hcard_single
      _ ≤ (3 * (D : ℝ)) * Gs := by
          apply mul_le_mul_of_nonneg_right _ hGs_nn
          have : (w : ℝ) ≤ D := by exact_mod_cast hwD
          push_cast; linarith
  -- Part 2: big cells bounded per color γ
  have hpart2_each : ∀ γ ∈ Finset.univ \ ch.usedColors,
      ∑ d ∈ bigCellVerts G (ch.K G) (colorClass φ γ) F, ch.Gval G F d ≤
        (if γ ∈ bigColors G ch φ W then (m' + 3 / 4) * Gs else 0) +
          ((Chain.step ch γ (colorClass φ γ)).Tval G F -
            m' * (Chain.step ch γ (colorClass φ γ)).Gstar G F) := by
    intro γ hγ
    set A := colorClass φ γ
    set S₂ := bigCellVerts G (ch.K G) A F
    set n := doubled G (ch.K G) A F
    by_cases hn0 : n = 0
    · have hS₂_empty : S₂ = ∅ := Finset.card_eq_zero.mp ((card_bigCellVerts G (ch.K G) A F).trans hn0)
      have hGplus0 : (Chain.step ch γ A).Gstar G F = 0 := by
        simp [Chain.Gstar, show doubled G (ch.K G) A F = 0 from hn0, gWeight]
      have hTplus0 : (Chain.step ch γ A).Tval G F = 0 := by
        unfold Chain.Tval Chain.Gval
        apply Finset.sum_eq_zero
        intro d _
        have hd0 : doubled G (ch.K G) A (F.erase d) = 0 :=
          Nat.le_zero.mp ((doubled_erase_le G (ch.K G) A F d).trans (le_of_eq hn0))
        simp [Chain.Gstar, hd0, gWeight]
      rw [hS₂_empty, Finset.sum_empty, hTplus0, hGplus0, mul_zero, sub_zero, add_zero]
      split_ifs
      · apply mul_nonneg (by linarith) hGs_nn
      · exact le_rfl
    · have hγ_big : γ ∈ bigColors G ch φ W := by
        rw [bigColors, Finset.mem_filter]
        refine ⟨hγ, ?_⟩
        have hpos : 0 < S₂.card := by rw [card_bigCellVerts]; omega
        obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
        rcases Finset.mem_biUnion.mp hd with ⟨u, huK, hdu⟩
        split_ifs at hdu with hc
        · have hu_col : φ u = some γ :=
            mem_colorClass.mp (cell_mem_A G (Finset.mem_inter.mp hdu).1)
          refine ⟨u, huK, hu_col, ?_⟩
          rw [recipSet_eq_cell_inter G hu_col]
          exact hc
        · exact (Finset.notMem_empty d hdu).elim
      rw [if_pos hγ_big]
      -- Lower bound T^+(γ) on S₂
      have hS₂_sub : S₂ ⊆ (Chain.step ch γ A).K G ∩ F := by
        intro d hd
        rcases Finset.mem_biUnion.mp hd with ⟨u, huK, hdu⟩
        split_ifs at hdu
        · exact Finset.mem_inter.mpr
            ⟨(Chain.mem_K_step G).mpr ⟨u, huK, (Finset.mem_inter.mp hdu).1⟩,
              (Finset.mem_inter.mp hdu).2⟩
        · exact (Finset.notMem_empty d hdu).elim
      have hT_ge : ∑ d ∈ S₂, ch.Gval G F d * gWeight (doubled G (ch.K G) A (F.erase d)) ≤
          (Chain.step ch γ A).Tval G F := by
        unfold Chain.Tval Chain.Gval
        change ∑ d ∈ S₂, (Chain.step ch γ A).Gstar G (F.erase d) ≤ _
        apply Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub
        intro d _ _
        exact (Chain.step ch γ A).Gstar_nonneg G (F.erase d)
      have hdiff_le :
          ∑ d ∈ S₂, ch.Gval G F d - (Chain.step ch γ A).Tval G F ≤
            Gs * (8 * uWeight n + 3 / 4) := by
        calc ∑ d ∈ S₂, ch.Gval G F d - (Chain.step ch γ A).Tval G F
            ≤ ∑ d ∈ S₂, ch.Gval G F d -
                ∑ d ∈ S₂, ch.Gval G F d * gWeight (doubled G (ch.K G) A (F.erase d)) := by linarith
          _ = ∑ d ∈ S₂, ch.Gval G F d * uWeight (doubled G (ch.K G) A (F.erase d)) := by
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro d _; unfold uWeight; ring
          _ ≤ ∑ d ∈ S₂, Gs * uWeight (doubled G (ch.K G) A (F.erase d)) := by
              apply Finset.sum_le_sum
              intro d _
              exact mul_le_mul_of_nonneg_right (ch.Gval_le_Gstar G F d) (uWeight_nonneg _)
          _ = Gs * ∑ d ∈ S₂, uWeight (doubled G (ch.K G) A (F.erase d)) := by
              rw [← Finset.mul_sum]
          _ ≤ Gs * (8 * uWeight n + 3 / 4) :=
              mul_le_mul_of_nonneg_left (ineq3 G (ch.K G) A F) hGs_nn
      have hG_diff : m' * (Gs - (Chain.step ch γ A).Gstar G F) = m' * uWeight n * Gs := by
        simp only [Chain.Gstar, Gs, uWeight, n]; ring
      have h8u : 8 * uWeight n * Gs ≤ m' * uWeight n * Gs := by
        apply mul_le_mul_of_nonneg_right _ hGs_nn
        exact mul_le_mul_of_nonneg_right hm' (uWeight_nonneg n)
      linarith
  have hpart2 :
      ∑ γ ∈ Finset.univ \ ch.usedColors,
        ∑ d ∈ bigCellVerts G (ch.K G) (colorClass φ γ) F, ch.Gval G F d ≤
      ((w : ℝ) - (ch.K G ∩ F).card) * (m' + 3 / 4) * Gs +
      ∑ γ ∈ Finset.univ \ ch.usedColors,
        ((Chain.step ch γ (colorClass φ γ)).Tval G F -
          m' * (Chain.step ch γ (colorClass φ γ)).Gstar G F) := by
    calc ∑ γ ∈ Finset.univ \ ch.usedColors,
          ∑ d ∈ bigCellVerts G (ch.K G) (colorClass φ γ) F, ch.Gval G F d
        ≤ ∑ γ ∈ Finset.univ \ ch.usedColors,
            ((if γ ∈ bigColors G ch φ W then (m' + 3 / 4) * Gs else 0) +
              ((Chain.step ch γ (colorClass φ γ)).Tval G F -
                m' * (Chain.step ch γ (colorClass φ γ)).Gstar G F)) :=
          Finset.sum_le_sum hpart2_each
      _ = (∑ γ ∈ Finset.univ \ ch.usedColors,
            if γ ∈ bigColors G ch φ W then (m' + 3 / 4) * Gs else 0) +
          ∑ γ ∈ Finset.univ \ ch.usedColors,
            ((Chain.step ch γ (colorClass φ γ)).Tval G F -
              m' * (Chain.step ch γ (colorClass φ γ)).Gstar G F) := by
          rw [Finset.sum_add_distrib]
      _ ≤ ((w : ℝ) - (ch.K G ∩ F).card) * (m' + 3 / 4) * Gs + _ := by
          gcongr
          have hsub : bigColors G ch φ W ⊆ Finset.univ \ ch.usedColors := Finset.filter_subset _ _
          have hsum_big :
              (∑ γ ∈ Finset.univ \ ch.usedColors,
                if γ ∈ bigColors G ch φ W then (m' + 3 / 4) * Gs else 0) =
              ((bigColors G ch φ W).card : ℝ) * ((m' + 3 / 4) * Gs) := by
            rw [← Finset.sum_filter]
            have hfilt : (Finset.univ \ ch.usedColors).filter (fun γ => γ ∈ bigColors G ch φ W) =
                bigColors G ch φ W := by
              ext γ; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hsub h
            rw [hfilt]; simp
          rw [hsum_big, mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by linarith) hGs_nn)
          have h2a := lemma2a G hcf hval W hmax hmatch
          have h2a' : ((bigColors G ch φ W).card : ℝ) + ((ch.K G ∩ F).card : ℝ) ≤ w := by
            exact_mod_cast h2a
          linarith
  linarith

end ChainEnds

end ReedLogFree
