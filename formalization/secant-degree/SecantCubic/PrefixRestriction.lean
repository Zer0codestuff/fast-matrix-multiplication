import SecantCubic.SelectedTypes
import SecantCubic.BranchProjector

/-!
# Restriction to untouched slots

Put the tested block last. Partial evaluation on that block intertwines
the remaining symmetries and all subsequent block projectors. These
identities allow central type selection on the remaining slots.
-/
noncomputable section
namespace SecantCubic.Cut
open Finset Equiv Selection YoungIdem YoungPieri SignedModel
open scoped Classical

variable {κ : CubicFormat} {D E : κ.Color → ℕ} {p t : ℕ}

def last (p t : ℕ) := univ.filter (fun i : Fin p => t ≤ i.val)

@[simp] theorem mem_last (i : Fin p) : i ∈ last p t ↔ t ≤ i.val := by simp [last]

variable (h : t ≤ p)

theorem rest : (univ : Finset (Fin t)).map (Fin.castLEEmb h) = univ \ last p t := by
  ext i
  simp only [mem_map,mem_univ,true_and,mem_sdiff,mem_last,not_le]
  exact ⟨fun ⟨a,ha⟩ => ha ▸ a.isLt,fun hi => ⟨⟨i.val,hi⟩,rfl⟩⟩

theorem last_card (ht : t ≤ p) : (last p t).card = p - t := by
  have he := congrArg Finset.card (rest ht)
  rw [card_map,card_univ,Fintype.card_fin,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at he
  have hh := (card_le_univ (last p t)).trans (Fintype.card_fin _).le
  omega

def up (a : Fin t) : Fin p := Fin.castLE h a

def upPos {c : κ.Color} (a : Pos κ t c) : Pos κ p c := (up h a.1,a.2)

def fill (_h : t ≤ p) (z : CubicWord κ D (Fin p)) (w : CubicWord κ D (Fin t)) :
    CubicWord κ D (Fin p) :=
  fun c x => if ht : x.1.val < t then w c (⟨x.1.val,ht⟩,x.2) else z c x

def front (t : ℕ) (h : t ≤ p) (z : CubicWord κ D (Fin p)) :
    CubicWord κ D (Fin t) := fun c a => z c (upPos (c := c) h a)

@[simp] theorem fill_up (z : CubicWord κ D (Fin p)) (w : CubicWord κ D (Fin t))
    (c : κ.Color) (a : Pos κ t c) :
    fill h z w c (upPos (c := c) h a) = w c a := by
  simp [fill,upPos,up,a.1.isLt]

@[simp] theorem fill_front (z : CubicWord κ D (Fin p)) : fill h z (front t h z) = z := by
  funext c a
  unfold fill
  split <;> rfl

def pin (z : CubicWord κ D (Fin p)) :
    CubicForm κ D (Fin p) →ₗ[ℂ] CubicForm κ D (Fin t) where
  toFun f w := f (fill h z w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An action on the prefix extended by the identity on the tested slots. -/
def Extends (π : Action κ t) (τ : Action κ p) :=
  (∀ c a, τ c (upPos (c := c) h a) = upPos (c := c) h (π c a)) ∧
  ∀ c (i : Fin p) j, t ≤ i.val → τ c (i,j) = (i,j)

theorem pin_move {π : Action κ t} {τ : Action κ p} (he : Extends h π τ)
    (z : CubicWord κ D (Fin p)) (f : CubicForm κ D (Fin p)) :
    pin h z (act τ f) = act π (pin h z f) := by
  funext w
  change f (moveCubicWord τ (fill h z w)) = f (fill h z (moveCubicWord π w))
  apply congrArg f
  funext c a
  by_cases ha : a.1.val < t
  · let b : Pos κ t c := (⟨a.1.val,ha⟩,a.2)
    change fill h z w c (τ c (upPos (c := c) h b)) =
      fill h z (moveCubicWord π w) c (upPos (c := c) h b)
    rw [he.1,fill_up,fill_up]; rfl
  · change fill h z w c (τ c (a.1,a.2)) = _
    rw [he.2 c _ _ (not_lt.mp ha)]
    simp [fill,ha]

theorem act_project {π : Action κ t} {τ : Action κ p} (he : Extends h π τ)
    (f : CubicForm κ D (Fin p)) :
    act τ (cubicProject (last p t) f) = cubicProject (last p t) (act τ f) := by
  funext w
  change cubicProject _ f (moveCubicWord τ w) = _
  unfold cubicProject
  congr 1
  refine sum_congr rfl fun σ _ => ?_
  have hc : (fun c => τ c * blockPerm (last p t) σ c) =
      fun c => blockPerm (last p t) σ c * τ c := by
    funext c
    apply Perm.Disjoint.commute
    intro ⟨i,j⟩
    by_cases hi : t ≤ i.val
    · exact Or.inl (he.2 c i j hi)
    · right; simp [blockPerm,hi]
  change f (moveCubicWord _ (moveCubicWord τ w)) = f (moveCubicWord τ (moveCubicWord _ w))
  rw [moveCubicWord_mul,hc,moveCubicWord_mul]


theorem pin_inv (z : CubicWord κ D (Fin p)) {f : CubicForm κ D (Fin p)}
    (hf : CubicInv f) : CubicInv (pin h z (cubicProject (last p t) f)) := by
  have inv (π : Action κ t) (τ : Action κ p) (he : Extends h π τ)
      (hs : ∀ w, f (moveCubicWord τ w) = f w) :
      ∀ w, pin h z (cubicProject (last p t) f) (moveCubicWord π w) =
        pin h z (cubicProject (last p t) f) w := by
    have e : act τ f = f := funext hs
    have eq := pin_move h he z (cubicProject (last p t) f)
    rw [act_project h he,e] at eq
    exact fun w => congrFun eq.symm w
  constructor
  · intro π
    refine inv _ _ ?_ (hf.1 (embedLeft h π))
    constructor
    · intro c a
      simp [slotPerm,upPos,up,embedLeft]
      rfl
    · intro c i j hi
      simp [slotPerm,embedLeft,not_lt.mpr hi]
  · intro π
    let τ (i : Fin p) (c : κ.Color) : Perm (Fin (κ.mult c)) :=
      if hi : i.val < t then π ⟨i.val,hi⟩ c else 1
    refine inv _ _ ?_ (hf.2 τ)
    constructor
    · intro c a
      simp [internalPerm,upPos,up,τ]
    · intro c i j hi
      simp [internalPerm,τ,not_lt.mpr hi]

def grow (U : Finset (Fin t)) := U.map (Fin.castLEEmb h)

theorem grow_cover {A : Finset (Fin t)} {L : List (Finset (Fin t))} (hl : CubicCover A L) :
    CubicCover (grow h A) (L.map (grow h)) := by
  induction hl with
  | nil => simp [grow,CubicCover.nil]
  | cons hsub hne _ ih =>
    apply CubicCover.cons (map_subset_map.mpr hsub) (map_nonempty.mpr hne)
    simpa only [grow,Finset.map_sdiff] using ih

def growEquiv (U : Finset (Fin t)) : U ≃ ↥(grow h U) :=
  Equiv.ofBijective (fun i => ⟨up h i.val,mem_map.mpr ⟨i.val,i.property,rfl⟩⟩)
    ⟨fun _ _ he => Subtype.ext (Fin.castLE_injective h (congrArg Subtype.val he)),by
      rintro ⟨i,hi⟩
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact ⟨⟨j,hj⟩,rfl⟩⟩

abbrev GroupAt (κ : CubicFormat) {n : ℕ} (U : Finset (Fin n)) :=
  (c : κ.Color) → Perm (↥U × Fin (κ.mult c))

def growGroup (U : Finset (Fin t)) : GroupAt κ U ≃ GroupAt κ (grow h U) :=
  Equiv.piCongrRight fun c => (Equiv.prodCongr (growEquiv h U)
    (Equiv.refl (Fin (κ.mult c)))).permCongr

theorem grow_block (U : Finset (Fin t)) (π : GroupAt κ U) :
    Extends h (blockPerm U π) (blockPerm (grow h U) (growGroup h U π)) := by
  constructor
  · rintro c ⟨a,j⟩
    have ha : up h a ∈ grow h U ↔ a ∈ U := mem_map' _
    by_cases hmem : a ∈ U
    · let i : ↥U := ⟨a,hmem⟩
      let g := Equiv.prodCongr (growEquiv h U) (Equiv.refl (Fin (κ.mult c)))
      have eq : growGroup h U π c (g (i,j)) = g (π c (i,j)) := by
        change g (π c (g.symm (g (i,j)))) = _
        rw [Equiv.symm_apply_apply]
      simp only [upPos,blockPerm,Equiv.coe_fn_mk,dite_eq_left (ha.mpr hmem),dite_eq_left hmem]
      exact congrArg (fun x => (x.1.val,x.2)) eq
    · simp [upPos,blockPerm,ha,hmem]
  · intro c i j hi
    have hn : i ∉ grow h U := by
      intro hx
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      exact a.isLt.not_ge hi
    simp [blockPerm,hn]

theorem pin_project (z : CubicWord κ D (Fin p)) (U : Finset (Fin t))
    (f : CubicForm κ D (Fin p)) :
    pin h z (cubicProject (grow h U) f) = cubicProject U (pin h z f) := by
  funext w
  have hc := Fintype.card_congr (growGroup (κ := κ) h U)
  change ((Fintype.card (GroupAt κ (grow h U)) : ℂ)⁻¹) *
    ∑ τ : GroupAt κ (grow h U), f (moveCubicWord (blockPerm _ τ) (fill h z w)) =
    ((Fintype.card (GroupAt κ U) : ℂ)⁻¹) *
    ∑ π : GroupAt κ U, pin h z f (moveCubicWord (blockPerm U π) w)
  rw [hc]
  congr 1
  symm
  exact Fintype.sum_equiv (growGroup h U) _ _ fun π =>
    congrFun (pin_move h (grow_block h U π) z f).symm w

theorem pin_list (z : CubicWord κ D (Fin p)) (L : List (Finset (Fin t)))
    (f : CubicForm κ D (Fin p)) :
    pin h z (cubicProjections (L.map (grow h)) f) = cubicProjections L (pin h z f) := by
  induction L generalizing f with
  | nil => rfl
  | cons S L ih => simp only [List.map_cons,cubicProjections,ih,pin_project]


theorem length_le (ht : t ≤ p) (c : κ.Color) : Length t c ≤ Length p c :=
  Nat.mul_le_mul_left _ ht

theorem slot_index (c : κ.Color) (i : Fin p) (j : Fin (κ.mult c)) :
    (Selection.slotOrder p c (i,j)).val = j.val + κ.mult c * i.val := rfl

theorem slot_prefix (c : κ.Color) (i : Fin p) (j : Fin (κ.mult c)) (t : ℕ) :
    (Selection.slotOrder p c (i,j)).val < Length t c ↔ i.val < t := by
  rw [slot_index]
  constructor
  · intro hlt
    by_contra! hge
    exact hlt.not_ge ((Nat.mul_le_mul_left (κ.mult c) hge).trans (Nat.le_add_left _ _))
  · intro hlt
    calc
      _ < κ.mult c + κ.mult c * i.val := Nat.add_lt_add_right j.isLt _
      _ = κ.mult c * (i.val+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hlt

theorem slot_extend (c : κ.Color) (π : Perm (Fin (Length t c))) :
    Extends h (singleAction (Selection.slotOrder t c) π)
      (singleAction (Selection.slotOrder p c) (embedLeft (length_le h c) π)) := by
  have he (a : Pos κ t c) :
      Selection.slotOrder p c (upPos (c := c) h a) =
      Fin.castLE (length_le h c) (Selection.slotOrder t c a) := rfl
  constructor
  · intro d a
    by_cases hd : d = c
    · subst d
      apply (Selection.slotOrder p c).injective
      rw [he]
      simp only [singleAction,Function.update_self,permCongr_apply,Equiv.symm_symm,
        Equiv.apply_symm_apply,he]
      rw [embedLeft]
      simp only [Equiv.coe_fn_mk,Fin.val_castLE,dite_eq_left (Selection.slotOrder t c a).isLt]
      rfl
    · simp [singleAction,hd]
  · intro d i j hi
    by_cases hd : d = c
    · subst d
      have hh := mt (slot_prefix c i j t).mp (not_lt.mpr hi)
      simp [singleAction,Equiv.permCongr,embedLeft,hh]
    · simp [singleAction,hd]

theorem prefix_central (z : CubicWord κ D (Fin p)) (c : κ.Color) (ν : YD.YDiag (Length t c))
    (f : CubicForm κ D (Fin p)) :
    pin h z (centralIdem (prefixRep (strandRep (Selection.slotOrder p c) D) (length_le h c)) ν f) =
      centralIdem (strandRep (Selection.slotOrder t c) D) ν (pin h z f) := by
  simp only [centralIdem,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  exact congrArg (fun x => _ • x) (pin_move h (slot_extend h c π) z f)

theorem suffix_fixed {b : ℕ} (c : κ.Color)
    (htc : Length t c + Length b c = Length p c)
    (π : Perm (Fin (Length b c))) (f : CubicForm κ D (Fin p)) :
    strandRep (Selection.slotOrder p c) D (embedRight htc π) (cubicProject (last p t) f) =
    cubicProject (last p t) f := by
  funext w
  refine cubicProject_sym _ _ (singleAction (Selection.slotOrder p c) (embedRight htc π)) ?_ _
  intro d i j hi
  by_cases hd : d = c
  · subst d
    have hh := (slot_prefix c i j t).mpr (lt_of_not_ge (mt (mem_last i).mpr hi))
    simp [singleAction,Equiv.permCongr,embedRight,not_le.mpr hh]
  · simp [singleAction,hd]

end SecantCubic.Cut
