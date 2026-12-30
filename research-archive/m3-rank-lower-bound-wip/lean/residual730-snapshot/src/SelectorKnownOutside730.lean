import SelectorSupport730
/-! An exterior selector when all outside labels have independent
projected W factors. This covers the exact-five and the three-known
extra exact-six cases uniformly. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem projected_known_outside_exclusion730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p t b:Fin 3→K) (j0 k0:Fin 3) (L O:Finset (Fin 21)) (X:Fin 21)
    (hd:Disjoint L O) (hq:q j0≠0) (hnq:q≠0) (hp:p≠0) (hX:T.V X∈pointBank q)
    (hs:∀n∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) n=0)
    (ht0:t≠0) (hb:b≠0) (ht:t k0≠0)
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=L) (h3:L.card=3)
    (hWLI:LinearIndependent K (fun i:{j // j∈O}=>colProj730 t k0 (T.W i.val)))
    (hNo:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3):False:=by
  classical
  obtain ⟨hWL,hLI⟩:=exact_old_W_bank730 h t b ht0 hb L hL h3
  apply projected_all_zero_impossible730 h q p j0 L O hd X hq hnq hp hX hs hLI _ hNo
  intro i hi
  ext j s
  have hh:=projectedWord730_sum_bank h q p j0 L O hd X hq hX hs j s
  have hh' := congrArg (colProj730 t k0) hh
  rw [map_add,map_sum,map_sum,map_zero] at hh'
  simp_rw [map_smul] at hh'
  have he:∑i:{a // a∈L},projectedWord730 T q p j0 i.val j s•colProj730 t k0 (T.W i.val)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    rw [(colProj730_eq_zero t k0 ht (T.W i.val)).mpr (hWL _ i.property),smul_zero]
  rw [he,zero_add] at hh'
  exact Fintype.linearIndependent_iff.mp hWLI _ hh' ⟨i,hi⟩

#print axioms projected_known_outside_exclusion730
end M3Low223
