import SmallQuadricNet
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
/-! Elementary replacement for the projective rank-one intersection
principle in 3x2 (and its transpose): first projection has a kernel, or
a graph of a square endomorphism contains an eigenvector. -/
namespace M3Foundation
open Module
variable {K V : Type*} [Field K] [IsAlgClosed K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem fullDim_pair_space_has_rankone (E:Submodule K (V×V))
    (hV:0<Module.finrank K V) (hE:Module.finrank K V≤Module.finrank K E) :
    ∃ x∈E,x≠0 ∧ (x.1=0 ∨ ∃ c:K,x.2=c•x.1) := by
  let f: E→ₗ[K]V := (LinearMap.fst K V V).comp E.subtype
  by_cases hk:f.ker=⊥
  · have hf:=LinearMap.ker_eq_bot.mp hk
    have hr:=LinearMap.finrank_range_of_inj hf
    have hmax := Submodule.finrank_le f.range
    have hrV:Module.finrank K f.range=Module.finrank K V := by omega
    have hs:Function.Surjective f := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrV)
    let e:=LinearEquiv.ofBijective f ⟨hf,hs⟩
    let g:E→ₗ[K]V := (LinearMap.snd K V V).comp E.subtype
    let C:Module.End K V := g.comp e.symm.toLinearMap
    have hpos:0<Module.finrank K V := hV
    have hdeg:C.charpoly.degree≠0 := by
      rw [Polynomial.degree_eq_natDegree C.charpoly_monic.ne_zero,LinearMap.charpoly_natDegree]
      exact_mod_cast hpos.ne'
    obtain ⟨mu,hr⟩:=IsAlgClosed.exists_root C.charpoly hdeg
    have hmu := (Module.End.hasEigenvalue_iff_isRoot_charpoly C mu).mpr hr
    obtain ⟨v,hv⟩:=hmu.exists_hasEigenvector
    let x:=e.symm v
    have hfx:x.val.1=v:=e.apply_symm_apply v
    have hgx:x.val.2=mu•v:=hv.apply_eq_smul
    refine ⟨x.val,x.property,?_,Or.inr ⟨mu,?_⟩⟩
    · intro hz
      exact hv.2 (by rw [← hfx,hz];rfl)
    · exact hgx.trans (congrArg (mu•·) hfx.symm)
  · obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hk
    refine ⟨x.val,x.property,?_,Or.inl hx⟩
    intro hz
    exact hx0 (Subtype.ext hz)

theorem threeDim_pair_space_has_rankone (E:Submodule K (V×V))
    (hV:Module.finrank K V≤3) (hE:3≤Module.finrank K E) :
    ∃ x∈E,x≠0 ∧ (x.1=0 ∨ ∃ c:K,x.2=c•x.1) := by
  have hmax := Submodule.finrank_le E
  rw [Module.finrank_prod] at hmax
  exact fullDim_pair_space_has_rankone E (by omega) (by omega)

#print axioms fullDim_pair_space_has_rankone
#print axioms threeDim_pair_space_has_rankone
end M3Foundation
