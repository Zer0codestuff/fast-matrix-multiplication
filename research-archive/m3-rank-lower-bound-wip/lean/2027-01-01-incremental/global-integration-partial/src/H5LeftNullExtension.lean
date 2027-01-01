import H5LeftNull

/-! Exact scalar extension of the rank-five exceptional polynomial.
The dimension-five image is precisely the hyperplane of the
nonzero left-null coefficient word in either field. -/
noncomputable section
namespace M3Integration
open Classical Module Polynomial
open scoped Matrix BigOperators
variable {F L:Type*} [Field F] [Field L]

def leftNullLin (b:Fin 6→F):(Fin 6→F)→ₗ[F]F where
  toFun x:=dotProduct b x
  map_add' x y:=dotProduct_add _ _ _
  map_smul' c x:=by simp [dotProduct_smul,smul_eq_mul]

theorem left_null_from_coefficients (r:Fin 7→Fin 3→F) (hRank:(movingHankel6 r).rank=5)
    (b:Fin 6→F) (hb:b≠0)
    (h0:∀s:Fin 3,∑j:Fin 6,b j*r (Fin.castLE (by decide:6≤7) j) s=0)
    (h1:∀s:Fin 3,∑j:Fin 6,b j*r ⟨j.val+1,by omega⟩ s=0):
    ∀t:F,veronese6 t∈(movingHankel6 r).mulVecLin.range↔(quinticPoly b).eval t=0 := by
  let R:=(movingHankel6 r).mulVecLin.range
  let l:=leftNullLin b
  have hh(q:Fin 2×Fin 3):l ((movingHankel6 r).col q)=0:=by
    rcases q with ⟨k,s⟩
    fin_cases k
    · exact h0 s
    · exact h1 s
  have hR:R≤l.ker:=by
    rw [show R=(movingHankel6 r).mulVecLin.range from rfl,Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro x ⟨q,rfl⟩
    exact LinearMap.mem_ker.mpr (hh q)
  have hl:l≠0:=by
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hb
    intro hz
    have hh:=(congrArg (fun l:(Fin 6→F)→ₗ[F]F=>l (Pi.single q 1)) hz)
    change dotProduct b (Pi.single q 1)=0 at hh
    exact hq (by simpa [dotProduct_single_one] using hh)
  have hker:=l.finrank_range_add_finrank_ker
  have hsurj:Function.Surjective l:=LinearMap.surjective_of_ne_zero hl
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self,finrank_fintype_fun_eq_card,Fintype.card_fin] at hker
  have he:R=l.ker:=Submodule.eq_of_le_of_finrank_le hR (by
    change Module.finrank F l.ker≤Module.finrank F (movingHankel6 r).mulVecLin.range
    rw [Matrix.finrank_range_mulVecLin,hRank]
    omega)
  intro t
  change veronese6 t∈R↔_
  rw [he,LinearMap.mem_ker,quinticPoly_eval]
  rfl

theorem h5_short_rank_scalar_extension (e:F→+*L) (r:Fin 7→Fin 3→F):
    (movingHankel6 (mapHankelRows e r)).rank=(movingHankel6 r).rank := by
  rw [←Matrix.finrank_span_range_col,←Matrix.finrank_span_range_col]
  exact scalar_extension_span_finrank e (movingHankel6 r).col

def h5LeftNullMap (e:F→+*L) (r:Fin 7→Fin 3→F) (N:H5LeftNullData r)
    (hRank:(movingHankel6 r).rank=5):H5LeftNullData (mapHankelRows e r) := by
  let b:Fin 6→L:=fun j=>e (N.b j)
  have hb:b≠0:=by
    intro hz
    apply N.hb
    funext j
    exact e.injective (by simpa [b] using congrFun hz j)
  have h0(s:Fin 3):∑j:Fin 6,b j*mapHankelRows e r (Fin.castLE (by decide:6≤7) j) s=0:=by
    simp only [b,mapHankelRows,←map_mul,←map_sum,N.h0,map_zero]
  have h1(s:Fin 3):∑j:Fin 6,b j*mapHankelRows e r ⟨j.val+1,by omega⟩ s=0:=by
    simp only [b,mapHankelRows,←map_mul,←map_sum,N.h1,map_zero]
  exact ⟨b,hb,h0,h1,left_null_from_coefficients _ ((h5_short_rank_scalar_extension e r).trans hRank) b hb h0 h1⟩

theorem quintic_map_eval (e:F→+*L) (b:Fin 6→F) (t:F):
    (quinticPoly (fun j=>e (b j))).eval (e t)=e ((quinticPoly b).eval t) := by
  rw [quinticPoly_eval,quinticPoly_eval]
  simp [map_sum,map_mul,map_pow]

set_option pp.fullNames true
#print axioms left_null_from_coefficients
#print axioms h5_short_rank_scalar_extension
#print axioms h5LeftNullMap
#print axioms quintic_map_eval
end M3Integration
