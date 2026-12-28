import SecantDegree.Projection

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical

variable {ι T : Type} {S : Finset T} {j : T}

def picks (I : Finset ι) (s : I → S) (j : T) (i : ι) : Perm T :=
  if h : i ∈ I then swap (s ⟨i,h⟩).val j else 1

abbrev Choice (ι : Type) (S : Finset T) := Σ I : Finset ι, I → S

private def addresses (j : T) (z : Choice ι S) (i : ι) : ↥(insert j S) :=
  if h : i ∈ z.1 then ⟨(z.2 ⟨i,h⟩).val, mem_insert_of_mem (z.2 ⟨i,h⟩).property⟩
  else ⟨j,mem_insert_self _ _⟩

private def readAddresses [Fintype ι] (a : ι → ↥(insert j S)) : Choice ι S :=
  let I := {i | (a i).val ≠ j}.toFinset
  ⟨I,fun i => ⟨(a i).val, (mem_insert.mp (a i).property).resolve_left (by
    simpa [I] using i.property)⟩⟩

private theorem choice_ext (a b : Choice ι S) (e : a.1 = b.1)
    (h : ∀ i hi hj, (a.2 ⟨i,hi⟩).val = (b.2 ⟨i,hj⟩).val) : a = b := by
  rcases a with ⟨I,s⟩
  rcases b with ⟨J,t⟩
  change I = J at e
  subst J
  exact congrArg (Sigma.mk I) (show s = t from funext fun i => Subtype.ext (h i i.2 i.2))

private def addressEquiv [Fintype ι] (hj : j ∉ S) : Choice ι S ≃ (ι → ↥(insert j S)) where
  toFun := addresses j
  invFun := readAddresses
  left_inv := by
    rintro ⟨I,s⟩
    have e : {i | (addresses j (⟨I,s⟩ : Choice ι S) i).val ≠ j}.toFinset = I := by
      ext i
      by_cases hi : i ∈ I
      · simp [addresses,hi,show (s ⟨i,hi⟩).val ≠ j from fun h => hj (h ▸ (s ⟨i,hi⟩).property)]
      · simp [addresses,hi]
    refine choice_ext _ _ e ?_
    intro i _ hi
    change i ∈ I at hi
    change (addresses j (⟨I,s⟩ : Choice ι S) i).val = _
    simp [addresses,hi]
  right_inv a := by
    funext i
    apply Subtype.ext
    by_cases h : (a i).val = j <;> simp [addresses,readAddresses,h]

private def decompose (hj : j ∉ S) :
    ((ι → ↥(insert j S)) × rows ι S) ≃ rows ι (insert j S) where
  toFun z := ⟨fun i => swap (z.1 i).val j * z.2.val i, fun i k hk => by
    rw [Perm.mul_apply,z.2.property i _ (fun h => hk (mem_insert_of_mem h))]
    exact swap_apply_of_ne_of_ne (fun h => hk (h.symm ▸ (z.1 i).property))
      (fun h => hk (h.symm ▸ mem_insert_self _ _))⟩
  invFun p := (fun i => ⟨p.val i j,(p.property i).mem (mem_insert_self _ _)⟩,
    ⟨fun i => swap (p.val i j) j * p.val i, fun i k hk => by
      rw [Perm.mul_apply]
      by_cases h : k = j
      · rw [h,swap_apply_left]
      · have ho : k ∉ insert j S := by simp [h,hk]
        rw [p.property i _ ho]
        exact swap_apply_of_ne_of_ne (fun e => ho (e.symm ▸ (p.property i).mem
          (mem_insert_self _ _))) h⟩)
  left_inv z := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      simp [z.2.property i j hj]
    · apply Subtype.ext
      funext i
      simp [z.2.property i j hj,← mul_assoc]
  right_inv p := by
    apply Subtype.ext
    funext i
    simp [← mul_assoc]

variable [Fintype ι] [Fintype T] {d : ι → ℕ}

/-- The exact coset sum, with one independent source per moved site. -/
theorem coset (hj : j ∉ S) {f : Form d T} (hf : Sym S f) (x : Word d T) :
    project (insert j S) f x * (S.card + 1 : ℂ) ^ Fintype.card ι =
      ∑ I : Finset ι, ∑ s : I → S, f (move (picks I s j) x) := by
  let e := (Equiv.prodCongr (addressEquiv (ι := ι) hj) (Equiv.refl (rows ι S))).trans
    (decompose hj)
  have ec : Fintype.card (rows ι (insert j S)) =
      (S.card + 1)^Fintype.card ι * Fintype.card (rows ι S) := by
    rw [← Fintype.card_congr (decompose (ι := ι) hj)]
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,card_insert_of_notMem hj]
  have ep (z : Choice ι S) (p : rows ι S) :
      (e (z,p)).val = picks z.1 z.2 j * p.val := by
    funext i
    change swap (addresses j z i).val j * p.val i = picks z.1 z.2 j i * p.val i
    by_cases h : i ∈ z.1 <;> simp [addresses,picks,h]; rfl
  unfold project
  rw [← Equiv.sum_comp e (fun p => f (move p.val x)), Fintype.sum_prod_type,ec]
  simp_rw [ep, move_mul, show ∀ p : rows ι S, ∀ y, f (move p.val y) = f y from
    fun p => hf _ p.property, sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [Fintype.sum_sigma]
  push_cast
  have hn : (Fintype.card (rows ι S) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hs : (S.card : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero S.card
  field_simp
end SecantDegree
