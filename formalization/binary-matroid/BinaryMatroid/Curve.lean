module

public import BinaryMatroid.Uniform

@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module LinearMap Submodule

variable {F : Type} [Field F] {m g a b c : ℕ}

def restrictEval {R : Type} [CommRing R] [Algebra F R]
    (ev : R →ₐ[F] Word F m) (L : Submodule F R) (S : Set (Fin m)) :
    L →ₗ[F] (S → F) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp (ev.toLinearMap.comp L.subtype)

/-- R is the affine ring of functions regular away from the single distinguished place.
The degree condition and both Riemann-Roch equalities are inputs. -/
structure OnePointCurveData (F : Type) [Field F] (m g : ℕ) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [algebra : Algebra F R]
  ev : R →ₐ[F] Word F m
  pole : R → ℕ
  pole_mul : ∀ u v, u ≠ 0 → v ≠ 0 → pole (u*v) = pole u + pole v
  L : ℕ → Submodule F R
  finite : ∀ t, Module.Finite F (L t)
  memL : ∀ t u, u ∈ L t ↔ u = 0 ∨ pole u ≤ t
  inj : ∀ t, t < m → Set.InjOn ev (L t)
  rr : ∀ t, 2*g ≤ t+1 → finrank F (L t) + g = t+1
  rr_vanish : ∀ t (S : Set (Fin m)), 2*g + S.ncard ≤ t+1 →
    finrank F (ker (restrictEval ev (L t) S)) + g + S.ncard = t+1

attribute [instance] OnePointCurveData.ring OnePointCurveData.algebra OnePointCurveData.domain

namespace OnePointCurveData
variable (P : OnePointCurveData F m g)

def code (t : ℕ) := (P.L t).map P.ev.toLinearMap

theorem divisor_kernel (t : ℕ) (S : Set (Fin m)) (v : P.L t) :
    v ∈ ker (restrictEval P.ev (P.L t) S) ↔ ∀ i ∈ S, P.ev v.val i = 0 := by
  rw [mem_ker]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i.val i.property⟩

theorem nested {t u : ℕ} (ht : t ≤ u) : P.L t ≤ P.L u :=
  fun _ hx => (P.memL _ _).mpr (((P.memL _ _).mp hx).imp_right fun l => l.trans ht)

theorem product {u v : P.R} (hu : u ∈ P.L a) (hv : v ∈ P.L b) : u*v ∈ P.L (a+b) := by
  by_cases h : u = 0
  · simp [h]
  by_cases j : v = 0
  · simp [j]
  apply (P.memL _ _).mpr
  right
  rw [P.pole_mul _ _ h j]
  exact Nat.add_le_add (((P.memL _ _).mp hu).resolve_left h)
    (((P.memL _ _).mp hv).resolve_left j)

theorem code_dimension (ha : 2*g ≤ a+1) (hm : a < m) :
    finrank F (P.code a) = a+1-g := by
  have he : Function.Injective (P.ev.toLinearMap.comp (P.L a).subtype) :=
    fun u v h => Subtype.ext (P.inj a hm u.property v.property h)
  have e := finrank_range_of_inj he
  rw [range_comp, (P.L a).range_subtype] at e
  rw [code,e]
  have := P.rr a ha
  omega

theorem surjective (S : Set (Fin m)) (hs : 2*g + S.ncard ≤ a+1) :
    Function.Surjective (fun x : P.code a => restrictWord S x.val) := by
  classical
  let f := restrictEval P.ev (P.L a) S
  have hf : Function.Surjective f := by
    have := P.finite a
    apply range_eq_top.mp
    apply eq_top_of_finrank_eq
    rw [finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hn := f.finrank_range_add_finrank_ker
    have hd := P.rr a (by omega)
    have hk : finrank F (ker f) + g + S.ncard = a+1 := P.rr_vanish a S hs
    omega
  intro u
  obtain ⟨v,hv⟩ := hf u
  exact ⟨⟨P.ev v.val,v.val,v.property,rfl⟩,hv⟩

theorem uniform (ha : 2*g ≤ a) (s : Word F m) :
    KWise (a-2*g+1) (fun x : P.code a => s+x.val) :=
  code_uniform _ (fun S hs => P.surjective S (by omega)) s

theorem jump (hc : 2*g ≤ c) (hpos : 0 < c) : ∃ ψ, ψ ∈ P.L c ∧ ψ ∉ P.L (c-1) := by
  apply exists_mem_notMem_of_lt
  apply lt_of_le_of_finrank_lt_finrank (P.nested (Nat.sub_le c 1))
  have h := P.rr (c-1) (by omega)
  have h' := P.rr c (by omega)
  omega

/-- Cancellation is done before evaluation, where pole orders are additive. -/
theorem no_overlap (hm : a+b+1+b < m) {ψ : P.R}
    (hψ : ψ ∈ P.L (a+b+1)) (hprev : ψ ∉ P.L (a+b))
    (v : Word F m) (hv : v ∈ P.code b)
    (hw : P.ev ψ * v ∈ P.code (a+b)) : v = 0 := by
  obtain ⟨u,hu,rfl⟩ := hv
  obtain ⟨w,hw,he⟩ := hw
  change P.ev w = P.ev ψ * P.ev u at he
  rw [← map_mul] at he
  have eq := P.inj _ hm (P.nested (by omega : a+b ≤ a+b+1+b) hw) (P.product hψ hu) he
  subst w
  have hn : ψ ≠ 0 := fun h => hprev (h.symm ▸ (P.L _).zero_mem)
  by_cases h : u = 0
  · rw [h,map_zero]
  have le := ((P.memL _ _).mp hw).resolve_left (mul_ne_zero hn h)
  rw [P.pole_mul _ _ hn h] at le
  exact (hprev ((P.memL _ _).mpr (Or.inr (by omega)))).elim

theorem compile (ha : 2*g ≤ a) (hb : 2*g ≤ b) (hm : a+b+1+b < m) :
    ∃ A : Defect F m (b+1-g), A.C = P.code a ∧ A.D = P.code b ∧ A.W = P.code (a+b) ∧
      (∃ ψ ∈ P.L (a+b+1), ψ ∉ P.L (a+b) ∧ A.s = P.ev ψ) ∧
      ∀ s, KWise (a-2*g+1) (fun x : A.C => s+x.val) := by
  obtain ⟨ψ,hψ,hprev⟩ := P.jump (c := a+b+1) (by omega) (by omega)
  have hn := P.no_overlap hm hψ hprev
  have hd := P.code_dimension (a := b) (by omega) (by omega)
  have hi : Function.Injective ((mulLeft F (P.ev ψ)).comp (P.code b).subtype) := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro x h
    apply Subtype.ext
    apply hn x.val x.property
    change P.ev ψ * x.val = 0 at h
    rw [h]
    exact zero_mem _
  have hs := finrank_range_of_inj hi
  rw [range_comp, (P.code b).range_subtype,hd] at hs
  have sep : Disjoint ((P.code b).map (mulLeft F (P.ev ψ))) (P.code (a+b)) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,hv,rfl⟩ hw
    rw [hn v hv hw,map_zero]
  have prod : ∀ x ∈ P.code a, ∀ v ∈ P.code b, x*v ∈ P.code (a+b) := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨u*v,P.product hu hv,map_mul P.ev u v⟩
  exact ⟨⟨P.code a,P.code b,P.code (a+b),P.ev ψ,hd,prod,hs,sep⟩,
    rfl,rfl,rfl,⟨ψ,hψ,hprev,rfl⟩,P.uniform ha⟩

end OnePointCurveData
end BinaryMatroid
