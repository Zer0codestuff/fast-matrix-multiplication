module

public import BinaryMatroid.SquareCode

/-! A one-coordinate modification of two copies preserves ordinary and dual
distance lower bounds, yet creates a weight-one product. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid.SquareCode
open Module LinearMap Submodule Finset

variable {F : Type} [Field F] {m k : ℕ}

attribute [-simp] Fin.natAdd_eq_addNat

def join (x y : Word F m) : Word F (m+m) :=
  Fin.append x y

def mix (D : Submodule F (Word F m)) (i : Fin m) : (D × D) →ₗ[F] Word F (m+m) where
  toFun p := join (p.1.val + Pi.single i (p.2.val i)) p.2.val
  map_add' := by
    intro x y
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [join,Pi.single_apply,ite_add_ite,add_add_add_comm]
    · simp [join]
  map_smul' := by
    intro c x
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [join,Pi.single_apply,mul_add,mul_ite]
    · simp [join]

variable (D : Submodule F (Word F m)) (i : Fin m)

@[simp] theorem mix_left (p : D × D) (j : Fin m) :
    mix D i p (Fin.castAdd m j) = p.1.val j + if j = i then p.2.val i else 0 := by
  simp [mix,join,Pi.single_apply]

@[simp] theorem mix_right (p : D × D) (j : Fin m) :
    mix D i p (Fin.natAdd m j) = p.2.val j := by simp [mix,join]

theorem mix_dimension : finrank F (range (mix D i)) = 2 * finrank F D := by
  have hi : Function.Injective (mix D i) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    rintro ⟨x,y⟩ h
    have hy : y = 0 := by
      exact Subtype.ext (funext fun j => by simpa using congrFun h (Fin.natAdd m j))
    subst y
    have hx : x = 0 := by
      exact Subtype.ext (funext fun j => by simpa using congrFun h (Fin.castAdd m j))
    simp [hx]
  rw [finrank_range_of_inj hi,Module.finrank_prod,two_mul]

private theorem left_small (S : Set (Fin (m+m))) :
    (Fin.castAdd m ⁻¹' S : Set (Fin m)).ncard ≤ S.ncard :=
  by
    rw [← Set.ncard_image_of_injective _ (Fin.castAdd_injective m m)]
    exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)

private theorem right_small (S : Set (Fin (m+m))) :
    (Fin.natAdd m ⁻¹' S : Set (Fin m)).ncard ≤ S.ncard :=
  by
    rw [← Set.ncard_image_of_injective _ (Fin.natAdd_injective m m)]
    exact Set.ncard_le_ncard (Set.image_preimage_subset _ _)

theorem mix_far (hd : Far D k) : Far (range (mix D i)) k := by
  rintro S hs _ ⟨⟨x,y⟩,rfl⟩ hz
  have hy : y = 0 := by
    apply Subtype.ext
    apply hd _ ((right_small S).trans hs) _ y.property
    intro j hj
    simpa using hz (Fin.natAdd m j) hj
  subst y
  have hx : x = 0 := by
    apply Subtype.ext
    apply hd _ ((left_small S).trans hs) _ x.property
    intro j hj
    simpa using hz (Fin.castAdd m j) hj
  subst x
  exact map_zero _

theorem mix_dual_far (hd : Far (dual D) k) : Far (dual (range (mix D i))) k := by
  intro S hs v hv hz
  have hl : (fun j : Fin m => v (Fin.castAdd m j)) ∈ dual D := by
    intro x hx
    have h := hv _ (LinearMap.mem_range_self (mix D i) (⟨x,hx⟩,0))
    simpa [Fin.sum_univ_add] using h
  have h₁ := hd _ ((left_small S).trans hs) _ hl (fun j hj => hz _ hj)
  have he (j : Fin m) : v (Fin.castAdd m j) = 0 := congrFun h₁ j
  have hr : (fun j : Fin m => v (Fin.natAdd m j)) ∈ dual D := by
    intro y hy
    have h := hv _ (LinearMap.mem_range_self (mix D i) (0,⟨y,hy⟩))
    simpa [Fin.sum_univ_add,he] using h
  have h₂ := hd _ ((right_small S).trans hs) _ hr (fun j hj => hz _ hj)
  funext j
  exact Fin.addCases he (fun j => congrFun h₂ j) j

theorem mix_bad (x : D) (hx : x.val i ≠ 0) : ¬ Far (square (range (mix D i))) 1 := by
  intro h
  let v := mix D i (x,0)
  let w := mix D i (0,x)
  have hm : v*w ∈ square (range (mix D i)) := subset_span
    ⟨v,mem_range_self _ _,w,mem_range_self _ _,rfl⟩
  have he := h {Fin.castAdd m i} (by simp) _ hm (by
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [v,w]
      intro hji
      simp [hji]
    · simp [v,w])
  have := congrFun he (Fin.castAdd m i)
  simp [v,w,hx] at this

end BinaryMatroid.SquareCode
