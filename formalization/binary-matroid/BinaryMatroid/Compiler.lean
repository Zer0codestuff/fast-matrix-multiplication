module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The quotient compiler. All spans are spans of labelled columns. -/
@[expose] public section
noncomputable section
namespace BinaryMatroid
open Module Submodule LinearMap

abbrev Word (F : Type) (m : ℕ) := Fin m → F

variable {F V U I : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U] {m d : ℕ}

def rk (F : Type) [Field F] [Module F V] (v : I → V) :=
  finrank F (span F (Set.range v))

theorem independent_iff [Fintype I] (v : I → V) :
    LinearIndependent F v ↔ Fintype.card I = rk F v :=
  linearIndependent_iff_card_eq_finrank_span

theorem map_dim (f : V →ₗ[F] U) (hf : Function.Injective f) (S : Submodule F V) :
    finrank F (S.map f) = finrank F S := by
  have hr := finrank_range_of_inj (f := f.comp S.subtype) (hf.comp S.subtype_injective)
  rwa [range_comp, S.range_subtype] at hr

theorem cols_span (f : Word F m →ₗ[F] V) :
    span F (Set.range (fun i => f (Pi.basisFun F (Fin m) i))) = range f := by
  rw [range_eq_map, ← (Pi.basisFun F (Fin m)).span_eq, Submodule.map_span, ← Set.range_comp]
  rfl

structure Defect (F : Type) [Field F] (m d : ℕ) where
  C : Submodule F (Word F m)
  D : Submodule F (Word F m)
  W : Submodule F (Word F m)
  s : Word F m
  dim : finrank F D = d
  product : ∀ x ∈ C, ∀ v ∈ D, x * v ∈ W
  shiftedDim : finrank F (D.map (mulLeft F s)) = d
  separate : Disjoint (D.map (mulLeft F s)) W

namespace Defect
variable (A : Defect F m d)

def D0 : Word F d →ₗ[F] Word F m :=
  A.D.subtype.comp (finBasisOfFinrankEq F A.D A.dim).equivFun.symm.toLinearMap

theorem D0_inj : Function.Injective A.D0 :=
  A.D.subtype_injective.comp (finBasisOfFinrankEq F A.D A.dim).equivFun.symm.injective

theorem D0_range : range A.D0 = A.D := by
  unfold D0
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (LinearEquiv.surjective _)),
    A.D.range_subtype]

theorem D0_mem (t : Word F d) : A.D0 t ∈ A.D := by
  rw [← A.D0_range]
  exact ⟨t, rfl⟩

def shifted : Word F d →ₗ[F] Word F m := (mulLeft F A.s).comp A.D0

theorem shifted_range : range A.shifted = A.D.map (mulLeft F A.s) := by
  rw [shifted, range_comp, A.D0_range]

theorem shifted_inj : Function.Injective A.shifted := by
  have h := A.shifted.finrank_range_add_finrank_ker
  rw [A.shifted_range, A.shiftedDim, finrank_fin_fun] at h
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

theorem left_inverse : ∃ f : (Word F m ⧸ A.W) →ₗ[F] Word F d,
    f.comp (A.W.mkQ.comp A.shifted) = LinearMap.id := by
  apply exists_leftInverse_of_injective
  apply ker_eq_bot'.mpr
  intro t ht
  have h : A.shifted t ∈ A.W := (Submodule.Quotient.mk_eq_zero A.W).mp ht
  apply A.shifted_inj
  rw [map_zero]
  exact Submodule.disjoint_def.mp A.separate _ (A.shifted_range ▸
    show A.shifted t ∈ range A.shifted from ⟨t, rfl⟩) h

/-- Split the independent shifted bank in the quotient by W. -/
def H : Word F m →ₗ[F] Word F d := A.left_inverse.choose.comp A.W.mkQ

theorem H_kills {w : Word F m} (hw : w ∈ A.W) : A.H w = 0 := by
  rw [H, comp_apply, show A.W.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw, map_zero]

theorem H_shift (t : Word F d) : A.H (A.s * A.D0 t) = t :=
  LinearMap.congr_fun A.left_inverse.choose_spec t

theorem H_bijective : Set.BijOn A.H (A.D.map (mulLeft F A.s) : Set (Word F m)) Set.univ := by
  rw [← A.shifted_range]
  refine ⟨Set.mapsTo_univ _ _, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩ _ ⟨u, rfl⟩ he
    change A.H (A.s * A.D0 t) = A.H (A.s * A.D0 u) at he
    rw [A.H_shift, A.H_shift] at he
    rw [he]
  · exact fun t _ => ⟨A.shifted t, ⟨t, rfl⟩, A.H_shift t⟩

abbrev Raw (F : Type) (m d : ℕ) := Word F m × Word F d

def topBank : Word F d →ₗ[F] Raw F m d := A.D0.prod 0
def bank (j : Fin d) := A.topBank (Pi.basisFun F (Fin d) j)
def fixed := span F (Set.range A.bank)
abbrev Space := Raw F m d ⧸ A.fixed

theorem fixed_range : A.fixed = range A.topBank := cols_span A.topBank

theorem fixed_dim : finrank F A.fixed = d := by
  rw [A.fixed_range, finrank_range_of_inj, finrank_fin_fun]
  exact fun _ _ he => A.D0_inj (congrArg Prod.fst he)

theorem bank_independent : LinearIndependent F A.bank := by
  rw [independent_iff, Fintype.card_fin]
  exact A.fixed_dim.symm

theorem space_dim : finrank F A.Space = m := by
  have h := A.fixed.finrank_quotient_add_finrank
  rw [A.fixed_dim, finrank_prod, finrank_fin_fun, finrank_fin_fun] at h
  exact Nat.add_right_cancel h

def raw (i : Fin m) (u : F) : Raw F m d :=
  (Pi.basisFun F (Fin m) i, u • A.H (Pi.basisFun F (Fin m) i))

def col (i : Fin m) (u : F) : A.Space := A.fixed.mkQ (A.raw i u)
def graph (z : Word F m) : Word F m →ₗ[F] Raw F m d :=
  LinearMap.id.prod (A.H.comp (mulLeft F z))
def residual (z : Word F m) := (A.H.comp (mulLeft F z)).comp A.D0
def contracted (z : Word F m) := A.fixed.mkQ.comp (A.graph z)

theorem graph_apply (z : Word F m) (i : Fin m) :
    A.graph z (Pi.basisFun F (Fin m) i) = A.raw i (z i) := by
  refine Prod.ext rfl ?_
  change A.H (z * Pi.basisFun F (Fin m) i) = _
  rw [raw, ← map_smul]
  congr 1
  ext j
  by_cases h : j = i <;> simp [Pi.basisFun_apply, h]

theorem col_span (z : Word F m) :
    span F (Set.range fun i => A.col i (z i)) = range (A.contracted z) := by
  rw [← cols_span]
  simp only [col, contracted, comp_apply, A.graph_apply]

theorem contracted_ker (z : Word F m) :
    ker (A.contracted z) = (ker (A.residual z)).map A.D0 := by
  ext v
  rw [mem_ker, contracted, comp_apply, show A.fixed.mkQ (A.graph z v) = 0 ↔
    A.graph z v ∈ A.fixed from Submodule.Quotient.mk_eq_zero _, A.fixed_range]
  constructor
  · rintro ⟨t, ht⟩
    have e : A.D0 t = v := congrArg Prod.fst ht
    subst v
    exact ⟨t, mem_ker.mpr (congrArg Prod.snd ht).symm, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, Prod.ext rfl (mem_ker.mp ht).symm⟩

theorem contracted_rank (z : Word F m) :
    rk F (fun i => A.col i (z i)) + d = m + finrank F (range (A.residual z)) := by
  rw [rk, A.col_span]
  have h := (A.contracted z).finrank_range_add_finrank_ker
  have g := (A.residual z).finrank_range_add_finrank_ker
  rw [A.contracted_ker, map_dim _ A.D0_inj, finrank_fin_fun] at h
  rw [finrank_fin_fun] at g
  exact (show ∀ a b c n r : ℕ, a + b = n → c + b = r → a + r = n + c by omega) _ _ _ _ _ h g

/-- Rank of the literal union before taking the quotient. -/
theorem elimination (z : Word F m) :
    finrank F (span F (Set.range (fun i => A.raw i (z i)) ∪ Set.range A.bank)) =
      m + finrank F (range (A.residual z)) := by
  rw [span_union, ← A.contracted_rank, rk, A.col_span]
  have rg : span F (Set.range fun i => A.raw i (z i)) = range (A.graph z) := by
    rw [← cols_span]
    simp only [A.graph_apply]
  rw [rg]
  change finrank F ↥(range (A.graph z) ⊔ A.fixed) = _
  have gi : Function.Injective (A.graph z) := fun _ _ h => congrArg Prod.fst h
  have inter : (range (A.graph z) ⊓ A.fixed) = (ker (A.contracted z)).map (A.graph z) := by
    ext v
    constructor
    · rintro ⟨⟨t, rfl⟩, ht⟩
      exact ⟨t, mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ht), rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, rfl⟩, (Submodule.Quotient.mk_eq_zero _).mp (mem_ker.mp ht)⟩
  have hs := finrank_sup_add_finrank_inf_eq (range (A.graph z)) A.fixed
  rw [inter, map_dim _ gi, finrank_range_of_inj gi, A.fixed_dim] at hs
  have h := (A.contracted z).finrank_range_add_finrank_ker
  apply Nat.add_right_cancel (m := finrank F ↥(ker (A.contracted z)))
  rw [hs, add_right_comm _ d, h]

theorem residual_center {x} (hx : x ∈ A.C) : A.residual x = 0 :=
  LinearMap.ext fun t => A.H_kills (A.product x hx _ (A.D0_mem t))

theorem residual_shift {x} (hx : x ∈ A.C) : A.residual (A.s + x) = LinearMap.id := by
  apply LinearMap.ext
  intro t
  change A.H ((A.s + x) * A.D0 t) = t
  rw [add_mul, map_add, A.H_shift, A.H_kills (A.product _ hx _ (A.D0_mem t)), add_zero]

theorem center_rank {x} (hx : x ∈ A.C) : rk F (fun i => A.col i (x i)) = m - d := by
  have h := A.contracted_rank x
  rw [A.residual_center hx, LinearMap.range_zero, finrank_bot] at h
  omega

theorem shift_rank {x} (hx : x ∈ A.C) :
    rk F (fun i => A.col i ((A.s + x) i)) = m := by
  have h := A.contracted_rank (A.s + x)
  rw [A.residual_shift hx, LinearMap.range_id, finrank_top, finrank_fin_fun] at h
  omega

theorem shift_basis {x} (hx : x ∈ A.C) :
    LinearIndependent F (fun i => A.col i ((A.s + x) i)) ∧
      span F (Set.range fun i => A.col i ((A.s + x) i)) = ⊤ := by
  refine ⟨(independent_iff _).mpr (by rw [Fintype.card_fin, A.shift_rank hx]), ?_⟩
  exact eq_top_of_finrank_eq ((A.shift_rank hx).trans A.space_dim.symm)

end Defect
end BinaryMatroid
