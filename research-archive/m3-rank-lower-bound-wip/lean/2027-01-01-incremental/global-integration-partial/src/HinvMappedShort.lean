import HinvMappedFrameDefs

/-! Exact scalar extension of the invertible short matrix.
The source body is split from the prior monolithic constructor. -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor M3Atoms
variable {F L:Type*} [Field F] [Field L]

theorem hinv_short_bijective_scalar_extension (r:Fin 7→Fin 3→F)
    (e:F→+*L) (hRank:(movingHankel6 r).rank=6):
    Function.Bijective (movingHankel6 (fun j q=>e (r j q))).mulVecLin := by
  let R:=movingHankel6 (fun j q=>e (r j q))
  have hB:=short_hankel_bijective_of_rank_six r hRank
  have hI:Function.Injective R.mulVecLin:=by
    change Function.Injective ((movingHankel6 r).map e).mulVecLin
    exact matrix_map_mulVecLin_injective e _ hB.injective
  refine ⟨hI,?_⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hh:=R.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr hI,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  change Module.finrank L R.mulVecLin.range=Module.finrank L (Fin 6→L)
  rw [hh,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]

set_option pp.fullNames true
#print axioms hinv_short_bijective_scalar_extension
end M3Integration
