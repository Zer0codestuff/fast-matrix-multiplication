import SecantCubic.CubicProjection

noncomputable section

namespace SecantCubic

open Finset Equiv MvPolynomial SecantDegree
open scoped Classical ComplexConjugate

section WordsAndForms

variable {κ : CubicFormat} {D : κ.Color → ℕ} {T : Type}

/-- Pure tensors span `SymTensor kappa D`. -/
theorem span_pureTensor_eq_top :
    Submodule.span ℂ (Set.range (pureTensor (κ := κ) (D := D))) = ⊤ := by
  classical
  rw [eq_top_iff]
  by_contra hnot
  have hne : Submodule.span ℂ (Set.range (pureTensor (κ := κ) (D := D))) ≠ ⊤ := fun h => hnot h.ge
  obtain ⟨φ, hφne, hφ0⟩ := Submodule.exists_le_ker_of_lt_top
    (Submodule.span ℂ (Set.range (pureTensor (κ := κ) (D := D)))) (lt_top_iff_ne_top.mpr hne)
  let c : SymBasisIdx κ D → ℂ := fun idx => φ (Pi.single idx 1)
  have hφ_eq : ∀ x : SymTensor κ D, φ x = ∑ idx : SymBasisIdx κ D, c idx * x idx := by
    intro x
    have hx : x = ∑ idx : SymBasisIdx κ D, x idx • Pi.single idx (1 : ℂ) := by
      ext idx; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine sum_congr rfl fun idx _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  let P : MvPolynomial (Σ c : κ.Color, Fin (D c)) ℂ :=
    ∑ idx : SymBasisIdx κ D, C (c idx) *
      ∏ a : κ.Color, ∏ j : Fin (κ.mult a), X ⟨a, (idx a).val j⟩
  have hP_eval : ∀ v : (Σ c : κ.Color, Fin (D c)) → ℂ, eval v P = 0 := by
    intro v
    let fv : SymFactors κ D := fun a i => v ⟨a, i⟩
    have hmem : pureTensor fv ∈ Submodule.span ℂ (Set.range (pureTensor (κ := κ) (D := D))) :=
      Submodule.subset_span ⟨fv, rfl⟩
    have hzero : φ (pureTensor fv) = 0 := hφ0 hmem
    rw [hφ_eq] at hzero
    simpa [P, pureTensor, fv, map_sum, map_mul, map_prod] using hzero
  have hP_zero : P = 0 := MvPolynomial.funext fun v => by rw [hP_eval v, map_zero]
  let mono (idx : SymBasisIdx κ D) : (Σ c : κ.Color, Fin (D c)) →₀ ℕ :=
    ∑ a : κ.Color, ∑ j : Fin (κ.mult a), Finsupp.single ⟨a, (idx a).val j⟩ 1
  have hmono_inj : Function.Injective mono := by
    intro idx₁ idx₂ h
    funext a
    apply Subtype.ext
    have hcount : ∀ x : Fin (D a),
        (univ.filter fun j => (idx₁ a).val j = x).card =
        (univ.filter fun j => (idx₂ a).val j = x).card := by
      intro x
      have hx := congrArg (fun f : (Σ c : κ.Color, Fin (D c)) →₀ ℕ => f ⟨a, x⟩) h
      have hsum_eq : ∀ idx : SymBasisIdx κ D,
          (mono idx) ⟨a, x⟩ = (univ.filter fun j => (idx a).val j = x).card := by
        intro idx
        have hfs : ∀ {ι : Type} (s : Finset ι) (f : ι → (Σ c : κ.Color, Fin (D c)) →₀ ℕ)
            (k : Σ c : κ.Color, Fin (D c)), (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
          intro ι s f k
          induction s using Finset.induction_on with
          | empty => simp
          | @insert y s hy ih => simp [Finset.sum_insert hy, ih]
        unfold mono
        simp_rw [hfs, Finsupp.single_apply]
        rw [Finset.sum_eq_single a]
        · rw [Finset.card_filter]
          exact sum_congr rfl fun j _ => by simp [eq_comm]
        · intro b _ hba
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : (⟨b, (idx b).val j⟩ : Σ c : κ.Color, Fin (D c)) ≠ ⟨a, x⟩ := by
            intro heq; exact hba (congrArg Sigma.fst heq)
          simp [Ne.symm hne]
        · intro ha; exact (ha (mem_univ a)).elim
      rw [← hsum_eq idx₁, ← hsum_eq idx₂]
      exact hx
    have hsort : ∀ (g : MonotoneTuple (D a) (κ.mult a)),
        (List.ofFn g.val).Pairwise (· ≤ ·) := fun g => by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact g.property (Fin.mk_le_mk.mpr hij.le)
    have hperm : (List.ofFn (idx₁ a).val).Perm (List.ofFn (idx₂ a).val) := by
      rw [List.perm_iff_count]
      intro x
      rw [List.count_ofFn, List.count_ofFn]
      simpa only [eq_comm] using hcount x
    have hlist : List.ofFn (idx₁ a).val = List.ofFn (idx₂ a).val :=
      List.Perm.eq_of_pairwise' (hsort (idx₁ a)) (hsort (idx₂ a)) hperm
    funext j
    have := congrArg (fun l : List (Fin (D a)) => l[j.val]?) hlist
    simpa [List.getElem?_ofFn, j.isLt] using this
  have hprod_mon : ∀ {ι : Type} (s : Finset ι) (f : ι → (Σ c : κ.Color, Fin (D c)) →₀ ℕ),
      (∏ j ∈ s, (monomial (f j) (1 : ℂ))) = monomial (∑ j ∈ s, f j) 1 := by
    intro ι s f
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a s ha ih =>
      rw [prod_insert ha, sum_insert ha, ih, monomial_mul_monomial, one_mul]
  have hP_as_mon : P = ∑ idx : SymBasisIdx κ D, MvPolynomial.monomial (mono idx) (c idx) := by
    unfold P
    refine sum_congr rfl fun idx _ => ?_
    have hprod : (∏ a : κ.Color, ∏ j : Fin (κ.mult a),
        (X ⟨a, (idx a).val j⟩ : MvPolynomial (Σ c : κ.Color, Fin (D c)) ℂ)) =
        monomial (mono idx) 1 := by
      unfold mono
      simp only [MvPolynomial.X]
      rw [Finset.prod_congr rfl fun a _ =>
        hprod_mon univ (fun j : Fin (κ.mult a) => Finsupp.single ⟨a, (idx a).val j⟩ 1)]
      exact hprod_mon univ (fun a : κ.Color => ∑ j : Fin (κ.mult a), Finsupp.single ⟨a, (idx a).val j⟩ 1)
    rw [hprod, MvPolynomial.C_mul_monomial, mul_one]
  have hc_zero : ∀ idx, c idx = 0 := by
    intro idx
    have hcoeff := congrArg (fun R : MvPolynomial (Σ c : κ.Color, Fin (D c)) ℂ => R.coeff (mono idx)) hP_zero
    rw [hP_as_mon, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
    simp only [MvPolynomial.coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single idx] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      rw [ite_eq_right (fun heq => hji (hmono_inj heq.symm))]
    · intro hmem; exact (hmem (mem_univ idx)).elim
  apply hφne
  apply LinearMap.ext
  intro x
  change φ x = 0
  rw [hφ_eq]
  simp [hc_zero]

set_option maxHeartbeats 850000 in
/-- Polarization of a homogeneous degree-`p` polynomial on `V_kappa(D)` to a `CubicInv` form. -/
theorem cubic_polarization {p : ℕ} (P : CubicPoly κ D) (hP : P.IsHomogeneous p) :
    ∃ f : CubicForm κ D (Fin p), CubicInv f ∧ ∀ x : SymTensor κ D, cubicDiag f x = eval x P := by
  classical
  have one : ∀ m : ↥P.support,
      ∃ f : CubicForm κ D (Fin p), CubicInv f ∧
        ∀ x : SymTensor κ D, cubicDiag f x = eval x (monomial m.val (P.coeff m.val)) := by
    intro m
    have hdeg : ∑ idx : SymBasisIdx κ D, m.val idx = p := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hP (mem_support_iff.mp m.property)
    let e := Fintype.equivOfCardEq (show Fintype.card (Fin p) =
      Fintype.card (Σ idx : SymBasisIdx κ D, Fin (m.val idx)) by simp [Fintype.card_sigma, hdeg])
    let w₀ : CubicWord κ D (Fin p) := fun c ⟨t, j⟩ => ((e t).1 c).val j
    let G := Perm (Fin p) × (Fin p → (c : κ.Color) → Perm (Fin (κ.mult c)))
    let act (g : G) (w : CubicWord κ D (Fin p)) : CubicWord κ D (Fin p) :=
      moveCubicWord (slotPerm g.1) (moveCubicWord (internalPerm g.2) w)
    let c₀ := P.coeff m.val
    let f : CubicForm κ D (Fin p) := fun w =>
      ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, if w = act g w₀ then c₀ else 0
    have hcardG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨f, ⟨?_, ?_⟩, ?_⟩
    · intro σ w
      unfold f
      congr 1
      let eqv : G ≃ G :=
        { toFun := fun ⟨π, τ⟩ => ⟨π * σ⁻¹, τ⟩
          invFun := fun ⟨π, τ⟩ => ⟨π * σ, τ⟩
          left_inv := fun ⟨π, τ⟩ => by ext <;> simp
          right_inv := fun ⟨π, τ⟩ => by ext <;> simp }
      refine Fintype.sum_equiv eqv _ _ fun ⟨π, τ⟩ => ?_
      have hiff : moveCubicWord (slotPerm σ) w = act ⟨π, τ⟩ w₀ ↔
          w = act (eqv ⟨π, τ⟩) w₀ := by
        constructor
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (σ⁻¹ t, j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (σ t, j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
      simp [hiff]
    · intro τ₀ w
      unfold f
      congr 1
      let eqv : G ≃ G :=
        { toFun := fun ⟨π, τ⟩ => ⟨π, fun t c => τ t c * (τ₀ (π⁻¹ t) c)⁻¹⟩
          invFun := fun ⟨π, τ⟩ => ⟨π, fun t c => τ t c * τ₀ (π⁻¹ t) c⟩
          left_inv := fun ⟨π, τ⟩ => by ext <;> simp
          right_inv := fun ⟨π, τ⟩ => by ext <;> simp }
      refine Fintype.sum_equiv eqv _ _ fun ⟨π, τ⟩ => ?_
      have hiff : moveCubicWord (internalPerm τ₀) w = act ⟨π, τ⟩ w₀ ↔
          w = act (eqv ⟨π, τ⟩) w₀ := by
        constructor
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (t, (τ₀ t c)⁻¹ j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
        · intro heq
          funext c ⟨t, j⟩
          have := congrFun (congrFun heq c) (t, τ₀ t c j)
          simpa [act, eqv, moveCubicWord, slotPerm, internalPerm] using this
      simp [hiff]
    · intro x
      unfold cubicDiag f
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      have hprod_act (g : G) : (∏ t : Fin p, x (slotIdx (act g w₀) t)) =
          ∏ t : Fin p, x (slotIdx w₀ t) := by
        have hslot : ∀ t : Fin p, slotIdx (act g w₀) t = slotIdx w₀ (g.1 t) := by
          intro t
          funext c
          exact sortTuple_comp_perm (fun j => w₀ c (g.1 t, j)) (g.2 (g.1 t) c)
        simp_rw [hslot]
        exact Equiv.prod_comp g.1 (fun t => x (slotIdx w₀ t))
      simp_rw [hprod_act]
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ hcardG, one_mul]
      rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      have hprod : (∏ t : Fin p, x (slotIdx w₀ t)) = ∏ idx : SymBasisIdx κ D, x idx ^ m.val idx := by
        have hw₀ : ∀ t : Fin p, slotIdx w₀ t = (e t).1 := by
          intro t; funext c
          apply Subtype.ext
          change ((e t).1 c).val ∘ Tuple.sort ((e t).1 c).val = ((e t).1 c).val
          rw [Tuple.sort_eq_refl_iff_monotone.mpr ((e t).1 c).property]; rfl
        simp_rw [hw₀]
        have he := Equiv.prod_comp e (fun b : Σ idx : SymBasisIdx κ D, Fin (m.val idx) => x b.1)
        rw [Fintype.prod_sigma] at he
        simpa using he
      rw [hprod]
  choose g hg he using one
  refine ⟨fun w => ∑ m : ↥P.support, g m w, ⟨?_, ?_⟩, ?_⟩
  · intro σ w; exact sum_congr rfl fun m _ => (hg m).1 σ w
  · intro τ w; exact sum_congr rfl fun m _ => (hg m).2 τ w
  · intro x
    conv_rhs => rw [P.as_sum, ← sum_attach, map_sum]
    unfold cubicDiag
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun m _ => he m x

/-- If `cubicDiag f` vanishes on all linear combinations of `v : R -> SymTensor kappa D`,
then `cubicEval f (v ∘ l) = 0` for every index assignment `l : T -> R`. -/
theorem cubicEval_span [Fintype T] {R : Type} [Fintype R] {f : CubicForm κ D T}
    (hf : CubicInv f) (v : R → SymTensor κ D)
    (hz : ∀ z : R → ℂ, cubicDiag f (fun idx => ∑ i, z i * v i idx) = 0) (l : T → R) :
    cubicEval f (v ∘ l) = 0 := by
  let h : (T → R) → ℂ := fun s => cubicEval f (v ∘ s)
  have he : h = 0 := by
    refine symmetric_test h (fun s σ => cubicEval_perm hf σ (v ∘ s)) ?_
    intro z
    specialize hz z
    unfold cubicDiag at hz
    simp_rw [Fintype.prod_sum, Finset.mul_sum] at hz
    rw [Finset.sum_comm] at hz
    rw [← hz]
    refine sum_congr rfl fun s _ => ?_
    unfold h cubicEval
    rw [Finset.sum_mul]
    refine sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [Function.comp_apply]
    ring
  exact congrFun he l

private def cubicSignature [Fintype T] {R : Type} (l : T → R) (w : CubicWord κ D T)
    (a : Σ c : κ.Color, T × Fin (κ.mult c)) : Σ c : κ.Color, R × Fin (D c) :=
  ⟨a.1, l a.2.1, w a.1 a.2⟩

private theorem cubicMatching [Fintype T] {R : Type} (l : T → R) (w₁ w₂ : CubicWord κ D T)
    (p : Perm (Σ c : κ.Color, T × Fin (κ.mult c)))
    (h : ∀ a, cubicSignature l w₂ (p a) = cubicSignature l w₁ a) :
    ∃ π : (c : κ.Color) → Perm (T × Fin (κ.mult c)),
      (∀ c t j, l (π c (t, j)).1 = l t) ∧ moveCubicWord π w₂ = w₁ := by
  have hfst : ∀ c (u : T × Fin (κ.mult c)), (p ⟨c, u⟩).1 = c :=
    fun c u => congrArg Sigma.fst (h ⟨c, u⟩)
  let act (c : κ.Color) (u : T × Fin (κ.mult c)) : T × Fin (κ.mult c) :=
    cast (by rw [hfst c u]) (p ⟨c, u⟩).2
  have heq_p : ∀ c u, p ⟨c, u⟩ = ⟨c, act c u⟩ := by
    intro c u
    apply Sigma.ext (hfst c u)
    exact (cast_heq _ _).symm
  have hinj : ∀ c, Function.Injective (act c) := by
    intro c u₁ u₂ hu
    have hp : p ⟨c, u₁⟩ = p ⟨c, u₂⟩ := by rw [heq_p, heq_p, hu]
    exact eq_of_heq (Sigma.mk.inj (p.injective hp)).2
  let π (c : κ.Color) : Perm (T × Fin (κ.mult c)) :=
    Equiv.ofBijective (act c) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj c, rfl⟩)
  have hpair : ∀ c u, (l (act c u).1, w₂ c (act c u)) = (l u.1, w₁ c u) := by
    intro c u
    have hh := h ⟨c, u⟩
    rw [heq_p] at hh
    exact eq_of_heq (Sigma.mk.inj hh).2
  refine ⟨π, fun c t j => congrArg Prod.fst (hpair c (t, j)), ?_⟩
  funext c u
  exact congrArg Prod.snd (hpair c u)

/-- Power test for all three cubic formats: any block-invariant `g` is orthogonal to `f`
whenever `cubicEval f` vanishes on `l`-constant pure inputs. -/
theorem cubic_pure_test [Fintype T] {R : Type} [Fintype R] (l : T → R)
    (f g : CubicForm κ D T)
    (hg : ∀ π : (c : κ.Color) → Perm (T × Fin (κ.mult c)),
      (∀ c t j, l (π c (t, j)).1 = l t) → ∀ w, g (moveCubicWord π w) = g w)
    (hz : ∀ v : R → SymFactors κ D, cubicEval f (fun t => pureTensor (v (l t))) = 0) :
    dot g f = 0 := by
  have hpow := power_test (cubicSignature l) f (fun w => conj (g w)) (by
    rintro w₁ w₂ ⟨p, hp⟩
    obtain ⟨π, hπ, rfl⟩ := cubicMatching l w₁ w₂ p hp
    rw [hg π hπ]) (by
    intro z
    specialize hz (fun r c i => z ⟨c, r, i⟩)
    rw [← hz]
    unfold cubicEval
    refine sum_congr rfl fun w _ => ?_
    congr 1
    calc
      ∏ a : Σ c : κ.Color, T × Fin (κ.mult c), z (cubicSignature l w a)
        = ∏ c : κ.Color, ∏ u : T × Fin (κ.mult c), z ⟨c, l u.1, w c u⟩ := Fintype.prod_sigma _
      _ = ∏ c : κ.Color, ∏ t : T, ∏ j : Fin (κ.mult c), z ⟨c, l t, w c (t, j)⟩ := by
          refine prod_congr rfl fun c _ => Fintype.prod_prod_type _
      _ = ∏ t : T, ∏ c : κ.Color, ∏ j : Fin (κ.mult c), z ⟨c, l t, w c (t, j)⟩ := Finset.prod_comm
      _ = ∏ t : T, pureTensor (fun c i => z ⟨c, l t, i⟩) (slotIdx w t) := by
          refine prod_congr rfl fun t _ => prod_congr rfl fun c _ => ?_
          unfold slotIdx sortTuple
          exact (Equiv.prod_comp (Tuple.sort (fun j => w c (t, j)))
            (fun j => z ⟨c, l t, w c (t, j)⟩)).symm)
  unfold dot
  simpa [mul_comm] using hpow

end WordsAndForms

end SecantCubic
