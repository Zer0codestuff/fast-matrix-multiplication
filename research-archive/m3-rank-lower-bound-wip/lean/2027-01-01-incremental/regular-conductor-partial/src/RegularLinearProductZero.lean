import RegularRankTwoNormalGroups
/-! Product of two linear forms is identically zero only if one is
zero.  The elementary translate proof works in every characteristic. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K P:Type*} [Field K] [Fintype P]

theorem dotProduct_product_zero_right (r s:P→K) (hr:r≠0)
    (h:∀ x,dotProduct r x*dotProduct s x=0):s=0:=by
  classical
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
  let x:P→K:=Pi.single j 1
  have hx:dotProduct r x≠0:=by simp [x,dotProduct_single_one,hj]
  have hs:dotProduct s x=0:=(mul_eq_zero.mp (h x)).resolve_left hx
  have hh (y:P→K):dotProduct s y=0:=by
    by_cases hz:dotProduct r y=0
    · have hxy:=h (x+y)
      rw [dotProduct_add,dotProduct_add,hz,hs,add_zero,zero_add] at hxy
      exact (mul_eq_zero.mp hxy).resolve_left hx
    · exact (mul_eq_zero.mp (h y)).resolve_left hz
  funext j
  simpa [dotProduct_single_one] using hh (Pi.single j 1)

#print axioms dotProduct_product_zero_right
end M3Atoms
