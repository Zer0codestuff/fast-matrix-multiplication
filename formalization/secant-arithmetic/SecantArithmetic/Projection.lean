module
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace SecantArithmetic
open Finset
open scoped Classical Topology
open Module

variable {X : Type} [Fintype X] {m : ℕ}

omit [Fintype X] in
theorem exists_column_basis (v : X → Fin m → ℂ)
    (hv : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ p : Fin m → X, LinearIndependent ℂ (v ∘ p) := by
  obtain ⟨s, hsub, hs, hi⟩ := exists_linearIndependent ℂ (Set.range v)
  let b : Module.Basis s ℂ (Fin m → ℂ) := Module.Basis.mk hi (by rw [Subtype.range_coe, hs, hv])
  let _ : Finite s := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℂ (Fin m → ℂ))
  let _ := Fintype.ofFinite s
  have hcard : Fintype.card s = m := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : Fin m ≃ s := Fintype.equivOfCardEq (by simpa using hcard.symm)
  have hp (i : Fin m) : ∃ x : X, v x = (e i).val := hsub (e i).property
  choose p hp using hp
  refine ⟨p, ?_⟩
  have h : v ∘ p = ⇑(b.reindex e.symm) := by
    funext i
    simpa [Function.comp_def, b] using hp i
  rw [h]
  exact (b.reindex e.symm).linearIndependent

theorem ordered_columns (v : X → Fin m → ℂ) (w : X → ℕ)
    (hv : Submodule.span ℂ (Set.range v) = ⊤) :
    ∃ (p : Fin m → X) (b : Module.Basis (Fin m) ℂ (Fin m → ℂ)),
      (∀ i, b i = v (p i)) ∧ Function.Injective p ∧
      ∀ i x, w x < w (p i) → b.repr (v x) i = 0 := by
  classical
  let opts := (univ : Finset (Fin m → X)).filter fun p => LinearIndependent ℂ (v ∘ p)
  obtain ⟨p0,hp0⟩ := exists_column_basis v hv
  have hn : opts.Nonempty := ⟨p0, by simp [opts,hp0]⟩
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image opts (fun p => ∑ i, w (p i)) hn
  have hi : LinearIndependent ℂ (v ∘ p) := (mem_filter.mp hp).2
  let b : Module.Basis (Fin m) ℂ (Fin m → ℂ) := Module.Basis.mk hi (by
    rw [← hi.span_eq_top_of_card_eq_finrank' (by simp)])
  have hb (i : Fin m) : b i = v (p i) := by simp [b, Function.comp_def]
  refine ⟨p,b,hb, ?_, ?_⟩
  · intro i j hij
    exact hi.injective (congrArg v hij)
  · intro i x hlt
    by_contra hzero
    let p' := Function.update p i x
    have hd : b.det (v ∘ p') ≠ 0 := by
      rw [Module.Basis.det_apply]
      have he : b.toMatrix (v ∘ p') =
          (1 : Matrix (Fin m) (Fin m) ℂ).updateCol i (fun j => b.repr (v x) j) := by
        ext j k
        by_cases hki : k = i
        · subst k
          simp [p', Module.Basis.toMatrix_apply, Function.comp_def]
        · simp [p', Module.Basis.toMatrix_apply, Function.comp_def, hki, ← hb]
          simp [Matrix.one_apply, Finsupp.single_apply]
      rw [he]
      have hf : (fun j => b.repr (v x) j) =
           fun k => ∑ j : Fin m, b.repr (v x) j • (1 : Matrix (Fin m) (Fin m) ℂ) k j := by
        funext k
        simp [Matrix.one_apply, smul_eq_mul, mul_ite, Finset.sum_ite_eq]
      rw [hf, Matrix.det_updateCol_sum, Matrix.det_one, smul_eq_mul, mul_one]
      exact hzero
    have hp' : p' ∈ opts := by
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      exact (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hd)).1
    have hdif : ∑ j, w (p' j) < ∑ j, w (p j) := by
      rw [← sum_erase_add univ (fun j => w (p' j)) (mem_univ i),
          ← sum_erase_add univ (fun j => w (p j)) (mem_univ i)]
      have hsum : ∑ j ∈ univ.erase i, w (p' j) = ∑ j ∈ univ.erase i, w (p j) := by
        apply sum_congr rfl
        intro j hj
        simp [p', Function.update_of_ne (ne_of_mem_erase hj)]
      rw [hsum]
      simpa [p'] using hlt
    exact (not_lt_of_ge (hmin p' hp')) hdif

variable {Y : Type} [Fintype Y]

def fiberValues (v : X → Fin m → ℂ) (w : X → ℕ) (g : X → Y) (t : ℂ) (y : Y) :=
  ∑ x : X, if g x = y then t ^ w x • v x else 0

theorem fiber_rank {Y : Type} (v : X → Fin m → ℂ) (w : X → ℕ)
    (hw : Function.Injective w) (g : X → Y) (p : Fin m → X)
    (b : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (hb : ∀ i, b i = v (p i))
    (hz : ∀ i x, w x < w (p i) → b.repr (v x) i = 0) :
    ∃ t : ℂ, t ≠ 0 ∧ Nat.card (Set.range (g ∘ p)) ≤
      Module.finrank ℂ (Submodule.span ℂ (Set.range (fiberValues v w g t))) := by
  classical
  let Z := Set.range (g ∘ p)
  have hs (z : Z) : ∃ i : Fin m, g (p i) = z.val := z.property
  choose j hj using hs
  let A : ℂ → Matrix Z Z ℂ := fun t y z =>
    ∑ x : X, if g x = z.val then
      t ^ (w x - w (p (j y))) * b.repr (v x) (j y) else 0
  have hA0 : A 0 = 1 := by
    ext y z
    have he (x : X) : (if g x = z.val then
        (0 : ℂ) ^ (w x - w (p (j y))) * b.repr (v x) (j y) else 0) =
          if x = p (j y) ∧ y = z then 1 else 0 := by
      by_cases hx : x = p (j y)
      · subst x
        have hval : g (p (j y)) = z.val ↔ y = z := by
          rw [hj]
          exact Subtype.val_injective.eq_iff
        simp [hval, ← hb]
      · have hne : w x ≠ w (p (j y)) := fun hh => hx (hw hh)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hx, hz _ _ hlt]
        · simp [hx, zero_pow (Nat.sub_pos_of_lt hgt).ne']
    rw [Matrix.one_apply]
    simp only [A, he]
    by_cases hh : y = z
    · simp [hh]
    · simp [hh]
  have hc : Continuous A := by
    apply continuous_pi
    intro y
    apply continuous_pi
    intro z
    apply continuous_finsetSum
    intro x _
    by_cases hx : g x = z.val
    · simp only [ite_eq_left hx]; fun_prop
    · simp only [ite_eq_right hx]; fun_prop
  have hdet : (A 0).det ≠ 0 := by rw [hA0, Matrix.det_one]; norm_num
  have hd := hc.matrix_det.continuousAt.eventually_ne hdet
  have ht := (hd.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    (eventually_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))
  obtain ⟨t, ht, ht0⟩ := ht.exists
  have ht0 : t ≠ 0 := by simpa using ht0
  let L : (Fin m → ℂ) →ₗ[ℂ] (Z → ℂ) :=
    LinearMap.pi fun y => (t ^ w (p (j y)))⁻¹ • b.coord (j y)
  have hm : (fun z : Z => L (fiberValues v w g t z.val)) = (A t).col := by
    funext z y
    change (t ^ w (p (j y)))⁻¹ * b.coord (j y) (fiberValues v w g t z.val) = A t y z
    simp only [fiberValues, map_sum, mul_sum, A]
    apply sum_congr rfl
    intro x _
    by_cases h : g x = z.val
    · rw [ite_eq_left h, ite_eq_left h, map_smul, smul_eq_mul, Module.Basis.coord_apply]
      by_cases hl : w x < w (p (j y))
      · simp [hz _ _ hl]
      · have hp : t ^ (w x - w (p (j y))) * t ^ w (p (j y)) = t ^ w x := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_not_gt hl)]
        rw [← hp]
        field_simp
    · simp [h]
  have hi : LinearIndependent ℂ (fun z : Z => fiberValues v w g t z.val) := by
    apply LinearIndependent.of_comp L
    change LinearIndependent ℂ (fun z : Z => L (fiberValues v w g t z.val))
    rw [hm]
    exact Matrix.linearIndependent_cols_of_det_ne_zero ht
  let S := Submodule.span ℂ (Set.range (fiberValues v w g t))
  have hle : Submodule.span ℂ (Set.range (fun z : Z => fiberValues v w g t z.val)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact Submodule.subset_span ⟨z.val,rfl⟩
  refine ⟨t, ht0, ?_⟩
  rw [Nat.card_eq_fintype_card, ← finrank_span_eq_card hi]
  exact Submodule.finrank_mono hle

section Cubic
variable {a b c : ℕ}
abbrev Idx (a b c : ℕ) := Fin a × Fin b × Fin c
abbrev Tensor (a b c : ℕ) := Idx a b c → ℂ
def Pure (x : Tensor a b c) : Prop :=
  ∃ u : Fin a → ℂ, ∃ v : Fin b → ℂ, ∃ w : Fin c → ℂ,
    ∀ i, x i = u i.1 * v i.2.1 * w i.2.2

inductive RankLE : ℕ → Tensor a b c → Prop
  | zero : RankLE 0 0
  | cons {r : ℕ} {x y : Tensor a b c} (hx : Pure x) (hy : RankLE r y) :
      RankLE (r+1) (x+y)

theorem pure_zero : Pure (0 : Tensor a b c) := by
  exact ⟨0,0,0,by simp⟩

theorem RankLE.mono {r s : ℕ} {x : Tensor a b c} (h : RankLE r x) (hrs : r ≤ s) :
    RankLE s x := by
  induction hrs with
  | refl => exact h
  | step _ ih => simpa using RankLE.cons pure_zero ih

theorem RankLE.add {r s : ℕ} {x y : Tensor a b c} (hx : RankLE r x)
    (hy : RankLE s y) : RankLE (r+s) (x+y) := by
  induction hx with
  | zero => simpa using hy
  | @cons r x₀ x₁ hx₀ hx₁ ih =>
    convert RankLE.cons hx₀ ih using 1 <;> first | omega | simp [add_assoc]

def weights (x : Idx a b c) : ℕ :=
  x.2.2.val + c*x.2.1.val + (b*c)*x.1.val

theorem weights_injective : Function.Injective (weights (a:=a) (b:=b) (c:=c)) := by
  intro x y h
  have he : (finProdFinEquiv (x.1,finProdFinEquiv x.2) : Fin (a*(b*c))) =
      finProdFinEquiv (y.1,finProdFinEquiv y.2) := Fin.ext h
  have hp := finProdFinEquiv.injective he
  exact Prod.ext (congrArg (fun z : Fin a × Fin (b*c) => z.1) hp) (finProdFinEquiv.injective (congrArg (fun z : Fin a × Fin (b*c) => z.2) hp))

def fiberMap {Y : Type} (g : Idx a b c → Y) (t : ℂ) :
    (Y → ℂ) →ₗ[ℂ] Tensor a b c where
  toFun f := fun x => f (g x) * t ^ weights x
  map_add' f h := by ext x; simp [add_mul]
  map_smul' z f := by ext x; simp [mul_assoc]

theorem fiber_pure1 (t : ℂ) : ∀ x ∈ (fiberMap (fun x : Idx a b c => x.1) t).range, Pure x := by
  rintro x ⟨f,rfl⟩
  refine ⟨fun i => f i * t^((b*c)*i.val), fun j => t^(c*j.val), fun k => t^k.val, ?_⟩
  intro i
  simp [fiberMap, weights, pow_add]
  ring

theorem fiber_pure2 (t : ℂ) : ∀ x ∈ (fiberMap (fun x : Idx a b c => x.2.1) t).range, Pure x := by
  rintro x ⟨f,rfl⟩
  refine ⟨fun i => t^((b*c)*i.val), fun j => f j * t^(c*j.val), fun k => t^k.val, ?_⟩
  intro i
  simp [fiberMap, weights, pow_add]
  ring

theorem fiber_pure3 (t : ℂ) : ∀ x ∈ (fiberMap (fun x : Idx a b c => x.2.2) t).range, Pure x := by
  rintro x ⟨f,rfl⟩
  refine ⟨fun i => t^((b*c)*i.val), fun j => t^(c*j.val), fun k => f k * t^k.val, ?_⟩
  intro i
  simp [fiberMap, weights, pow_add]
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem one_space (L : Tensor a b c →ₗ[ℂ] V) (hL : Function.Surjective L)
    (h : ℕ) (hm : h^3 < Module.finrank ℂ V) :
    ∃ P : Submodule ℂ (Tensor a b c), (∀ x ∈ P, Pure x) ∧
      h+1 ≤ Module.finrank ℂ (P.map L) := by
  classical
  let m := Module.finrank ℂ V
  let E := (Module.finBasis ℂ V).equivFun
  let v : Idx a b c → Fin m → ℂ := fun x => E (L (Pi.single x 1))
  have hv : Submodule.span ℂ (Set.range v) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z,hz⟩ := hL (E.symm y)
    have hz' := (Pi.basisFun ℂ (Idx a b c)).sum_repr z
    simp only [Pi.basisFun_repr, Pi.basisFun_apply] at hz'
    have hy : y = ∑ x : Idx a b c, z x • v x := by
      simp only [v, ← E.map_smul, ← map_sum, ← L.map_smul, ← map_sum, hz', hz]
      exact (E.apply_symm_apply y).symm
    rw [hy]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x,rfl⟩)
  obtain ⟨p,B,hB,hp,hz⟩ := ordered_columns v weights hv
  let g1 : Idx a b c → Fin a := fun x => x.1
  let g2 : Idx a b c → Fin b := fun x => x.2.1
  let g3 : Idx a b c → Fin c := fun x => x.2.2
  have hc : m ≤ Nat.card (Set.range (g1 ∘ p)) *
      Nat.card (Set.range (g2 ∘ p)) * Nat.card (Set.range (g3 ∘ p)) := by
    let f : Fin m → (Set.range (g1 ∘ p)) × (Set.range (g2 ∘ p)) × (Set.range (g3 ∘ p)) :=
      fun i => (⟨g1 (p i),i,rfl⟩,⟨g2 (p i),i,rfl⟩,⟨g3 (p i),i,rfl⟩)
    have hf : Function.Injective f := by
      intro i j hh
      apply hp
      exact Prod.ext (congrArg (fun z => z.1.val) hh)
        (Prod.ext (congrArg (fun z => z.2.1.val) hh) (congrArg (fun z => z.2.2.val) hh))
    have hh := Fintype.card_le_of_injective f hf
    simpa [Nat.card_eq_fintype_card, mul_assoc] using hh
  have hsome : h+1 ≤ Nat.card (Set.range (g1 ∘ p)) ∨
      h+1 ≤ Nat.card (Set.range (g2 ∘ p)) ∨
      h+1 ≤ Nat.card (Set.range (g3 ∘ p)) := by
    by_contra hh
    push Not at hh
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (show Nat.card (Set.range (g1 ∘ p)) ≤ h by omega)
      (show Nat.card (Set.range (g2 ∘ p)) ≤ h by omega))
      (show Nat.card (Set.range (g3 ∘ p)) ≤ h by omega)
    unfold m at hc
    have he : h*h*h = h^3 := by ring
    rw [he] at hprod
    omega
  have step {Y : Type} [Fintype Y] (g : Idx a b c → Y)
      (hg : h+1 ≤ Nat.card (Set.range (g ∘ p)))
      (hPure : ∀ t x, x ∈ (fiberMap g t).range → Pure x) :
      ∃ P : Submodule ℂ (Tensor a b c), (∀ x ∈ P, Pure x) ∧
        h+1 ≤ Module.finrank ℂ (P.map L) := by
    obtain ⟨t,_,ht⟩ := fiber_rank v weights weights_injective g p B hB hz
    let P := (fiberMap g t).range
    let S := (P.map L).map E.toLinearMap
    have hle : Submodule.span ℂ (Set.range (fiberValues v weights g t)) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      refine ⟨L (fiberMap g t (Pi.single y 1)), ⟨_, ⟨_, rfl⟩,rfl⟩, ?_⟩
      have he : fiberMap g t (Pi.single y 1) =
          ∑ x : Idx a b c, (if g x = y then t ^ weights x else 0) • Pi.single x 1 := by
        have he' := ((Pi.basisFun ℂ (Idx a b c)).sum_repr (fiberMap g t (Pi.single y 1))).symm
        simp only [Pi.basisFun_apply, Pi.basisFun_repr] at he'
        rw [he']
        apply sum_congr rfl
        intro x _
        simp [fiberMap, Pi.single_apply, eq_comm]
      rw [he]
      simp only [map_sum, map_smul, LinearEquiv.coe_toLinearMap, v, fiberValues]
      congr 1
      funext x
      split <;> simp_all
    have hS : Module.finrank ℂ S ≤ Module.finrank ℂ (P.map L) := by
      let F : (P.map L) →ₗ[ℂ] (Fin m → ℂ) := E.toLinearMap.comp (P.map L).subtype
      have hf : F.range = S := by
        ext y
        constructor
        · rintro ⟨z,rfl⟩
          exact ⟨z.val,z.property,rfl⟩
        · rintro ⟨z,hz,rfl⟩
          exact ⟨⟨z,hz⟩,rfl⟩
      rw [← hf]
      exact F.finrank_range_le
    exact ⟨P,hPure t, hg.trans (ht.trans ((Submodule.finrank_mono hle).trans hS))⟩
  rcases hsome with hh | hh | hh
  · exact step g1 hh fiber_pure1
  · exact step g2 hh fiber_pure2
  · exact step g3 hh fiber_pure3

omit [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] in
theorem projection_cover (h : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V],
      ∀ (L : Tensor a b c →ₗ[ℂ] V), Function.Surjective L →
        Module.finrank ℂ V ≤ h^3 →
        ∃ P : Submodule ℂ (Tensor a b c), P.map L = ⊤ ∧
          ∀ x ∈ P, RankLE (3*h^2) x := by
  induction h with
  | zero =>
    intro V _ _ _ L hL hm
    have hzero : Module.finrank ℂ V = 0 := by simpa using hm
    have : Subsingleton V := Module.finrank_zero_iff.mp hzero
    refine ⟨⊥, ?_, ?_⟩
    · ext y
      simp [Subsingleton.elim y 0]
    · intro x hx
      have : x = 0 := (Submodule.mem_bot ℂ).mp hx
      subst x
      simpa using (RankLE.zero : RankLE 0 (0 : Tensor a b c))
  | succ h ih =>
    have aux (k : ℕ) :
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V],
        ∀ (L : Tensor a b c →ₗ[ℂ] V), Function.Surjective L →
          Module.finrank ℂ V ≤ h^3+k*(h+1) →
          ∃ P : Submodule ℂ (Tensor a b c), P.map L = ⊤ ∧
            ∀ x ∈ P, RankLE (3*h^2+k) x := by
      induction k with
      | zero =>
        intro V _ _ _ L hs hm
        simpa using ih V L hs (by simpa using hm)
      | succ k ik =>
        intro V _ _ _ L hs hm
        by_cases hsmall : Module.finrank ℂ V ≤ h^3
        · obtain ⟨P,hP,hR⟩ := ih V L hs hsmall
          exact ⟨P,hP,fun x hx => (hR x hx).mono (by omega)⟩
        · obtain ⟨A,hpure,hA⟩ := one_space L hs h (Nat.lt_of_not_ge hsmall)
          let Q := A.map L
          let L' := Q.mkQ.comp L
          have hL' : Function.Surjective L' := Q.mkQ_surjective.comp hs
          have hd := Q.finrank_quotient_add_finrank
          have hm' : Module.finrank ℂ (V ⧸ Q) ≤ h^3 + k*(h+1) := by
            change h+1 ≤ Module.finrank ℂ Q at hA
            rw [Nat.succ_mul] at hm
            omega
          obtain ⟨P,hP,hR⟩ := ik (V ⧸ Q) L' hL' hm'
          refine ⟨A ⊔ P, ?_, ?_⟩
          · apply top_unique
            intro y _
            have hy : Q.mkQ y ∈ P.map L' := by rw [hP]; trivial
            obtain ⟨p,hp,he⟩ := Submodule.mem_map.mp hy
            have he' : y - L p ∈ Q := by
              apply (Submodule.Quotient.eq Q).mp
              exact he.symm
            obtain ⟨x,hx,hx'⟩ := Submodule.mem_map.mp he'
            refine Submodule.mem_map.mpr ⟨x+p, Submodule.mem_sup.mpr ⟨x,hx,p,hp,rfl⟩, ?_⟩
            rw [map_add,hx',sub_add_cancel]
          · intro x hx
            obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
            simpa [Nat.add_assoc] using RankLE.cons (hpure y hy) (hR z hz)
    intro V _ _ _ L hs hm
    have hm' : Module.finrank ℂ V ≤ h^3+(3*(h+1))*(h+1) := by
      calc
        _ ≤ (h+1)^3 := hm
        _ ≤ h^3+(3*(h+1))*(h+1) := by nlinarith
    obtain ⟨P,hP,hR⟩ := aux (3*(h+1)) V L hs hm'
    exact ⟨P,hP,fun x hx => (hR x hx).mono (by nlinarith)⟩

end Cubic
end SecantArithmetic
