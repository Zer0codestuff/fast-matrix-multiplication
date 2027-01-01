import RegularPartialBlockShapes
/-! In the selected two-word frame, one distinguished mask is zero
on every omitted label and the corresponding physical second
representative is annihilated there. Thus compatibility for pairs
with the distinguished input holds in the entire physical bank,
even if the omitted U-plane moves. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem partialRep_special_full_compat
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta k:Fin 3→K) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (d:T.conductorD eta) (w:partialSecondConductor T eta G)
    (hmask:∀ i∉G,T.maskLin eta k i=0)
    (hzero:∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (u:Fin 3→K):
    h.firstRepLin eta d k*(PartialRep T eta G hB u w).val=
      h.firstRepLin eta d u*(PartialRep T eta G hB k w).val:=by
  classical
  rw [←h.mul_cycleCB,←h.mul_cycleCB]
  apply Finset.sum_congr rfl
  intro i hi
  rw [h.gamma_firstRepLin,h.gamma_firstRepLin]
  by_cases hI:i∈G
  · rw [partialRep_beta T eta G hB u w ⟨i,hI⟩,
      partialRep_beta T eta G hB k w ⟨i,hI⟩]
    congr 1
    ring
  · rw [hmask i hI,hzero i hI,zero_mul,mul_zero,zero_mul,zero_smul]

theorem RegularResponseRows.semi_special_compat_rowtwo
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (r:Fin 3→K) (hpoint:(PartialRep T eta G hB (unitVec 2) w).val=Matrix.vecMulVec (unitVec 2) r)
    (hmask:∀ i∉G,T.maskLin eta (unitVec 2) i=0)
    (hzero:∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 2) w).val i=0)
    (u:Fin 3→K):
    Matrix.vecMul (unitVec 2) (PartialRep T eta G hB u w).val=u 2•r:=by
  obtain ⟨d,hLam⟩:=c.semi_firstrep_exists_nonzero_lambda heta he
  have hunit(j:Fin 3):
      Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (unitVec j) w).val=
      (if j=2 then 1 else 0)•r:=by
    by_cases hj:j=2
    · subst j
      rw [hpoint,Matrix.vecMul_vecMulVec,if_pos rfl]
      simp [unitVec,dotProduct_single_one]
    · have hh:=congrArg (Matrix.vecMul (unitVec 2)) (partialRep_special_full_compat h eta (unitVec 2) G hB d w hmask hzero (unitVec j))
      rw [←Matrix.vecMul_vecMul,←Matrix.vecMul_vecMul,
        c.semi_rowtwo_at_unit heta d 2,c.semi_rowtwo_at_unit heta d j,
        if_pos rfl,if_neg hj,zero_smul,Matrix.zero_vecMul,Matrix.smul_vecMul] at hh
      rw [if_neg hj,zero_smul]
      exact (smul_eq_zero.mp hh).resolve_left hLam
  let L:=(rowApply (unitVec 2)).comp (((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w))
  have hu:u=∑ j,u j•unitVec j:=by funext j;simp [unitVec,Pi.single_apply]
  change L u=u 2•r
  conv_lhs=>rw [hu,map_sum]
  rw [Fin.sum_univ_three,map_smul,map_smul,map_smul]
  change u 0•Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (unitVec 0) w).val+
    u 1•Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (unitVec 1) w).val+
    u 2•Matrix.vecMul (unitVec 2) (PartialRep T eta G hB (unitVec 2) w).val=_
  rw [hunit 0,hunit 1,hunit 2]
  simp

theorem RegularResponseRows.jordan_special_compat_rowone
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (heta:eta≠0) (he:Module.finrank K (T.conductorE eta)=4)
    (G:Finset I) (hB:Function.Injective (partialBetaLin T G)) (w:partialSecondConductor T eta G)
    (r:Fin 3→K) (hpoint:(PartialRep T eta G hB (unitVec 0) w).val=Matrix.vecMulVec (unitVec 0) r)
    (hmask:∀ i∉G,T.maskLin eta (unitVec 0) i=0)
    (hzero:∀ i∉G,T.beta (PartialRep T eta G hB (unitVec 0) w).val i=0)
    (u:Fin 3→K):
    Matrix.vecMul (unitVec 1) (PartialRep T eta G hB u w).val=u 1•r:=by
  obtain ⟨d,hLam⟩:=c.jordan_firstrep_exists_nonzero_lambda heta he
  have hunit(j:Fin 3):
      Matrix.vecMul (unitVec 1) (PartialRep T eta G hB (unitVec j) w).val=
      (if j=1 then 1 else 0)•r:=by
    have hh:=partialRep_special_full_compat h eta (unitVec 0) G hB d w hmask hzero (unitVec j)
    rw [c.jordan_special_firstrep_outer heta d,hpoint,Matrix.smul_mul,jordanSpecialUnit,Matrix.vecMulVec_mul,Matrix.mul_vecMulVec] at hh
    have hh' := congrArg (Matrix.vecMul (unitVec (K:=K) 1)) hh
    rw [Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec] at hh'
    have hC:=regularJordan_joint_coordinates (h.firstRepLin eta d (unitVec j))
      (c.joint_symmetry heta (firstRep_mem_physicalE h eta d (unitVec j)))
    have hcoord:dotProduct (unitVec (K:=K) 1) ((h.firstRepLin eta d (unitVec j)).mulVec (unitVec 0))=
        if j=1 then jordanLambda h eta d else 0:=by
      have hh:=congrFun (c.jordan_rowzero_at_unit heta d j) 1
      rw [show Matrix.vecMul (unitVec 0) (h.firstRepLin eta d (unitVec j)) 1=
        h.firstRepLin eta d (unitVec j) 0 1 by simp [unitVec,Matrix.single_one_vecMul,Matrix.row_apply]] at hh
      rw [show dotProduct (unitVec (K:=K) 1) ((h.firstRepLin eta d (unitVec j)).mulVec (unitVec 0))=
        h.firstRepLin eta d (unitVec j) 1 0 by simp [unitVec,dotProduct_single_one,Matrix.mulVec_single_one,Matrix.col_apply],
        hC.2.2 1 0]
      simpa [unitVec] using hh
    rw [hcoord] at hh'
    have hL:dotProduct (unitVec (K:=K) 1) (unitVec 1)=1:=by simp [unitVec,dotProduct_single_one]
    rw [hL,one_smul] at hh'
    by_cases hj:j=1
    · rw [if_pos hj,one_smul]
      rw [if_pos hj] at hh'
      have hh'' :=congrArg (fun x:Fin 3→K=>(jordanLambda h eta d)⁻¹•x) hh'
      simpa only [smul_smul,inv_mul_cancel₀ hLam,one_smul] using hh''
    · rw [if_neg hj,zero_smul]
      rw [if_neg hj,zero_smul] at hh'
      exact (smul_eq_zero.mp hh').resolve_left hLam
  let L:=(rowApply (unitVec 1)).comp (((rightApply (S:=Fin 3) eta).ker).subtype.comp (PartialRepInU T eta G hB w))
  have hu:u=∑ j,u j•unitVec j:=by funext j;simp [unitVec,Pi.single_apply]
  change L u=u 1•r
  conv_lhs=>rw [hu,map_sum]
  rw [Fin.sum_univ_three,map_smul,map_smul,map_smul]
  change u 0•Matrix.vecMul (unitVec 1) (PartialRep T eta G hB (unitVec 0) w).val+
    u 1•Matrix.vecMul (unitVec 1) (PartialRep T eta G hB (unitVec 1) w).val+
    u 2•Matrix.vecMul (unitVec 1) (PartialRep T eta G hB (unitVec 2) w).val=_
  rw [hunit 0,hunit 1,hunit 2]
  simp

#print axioms partialRep_special_full_compat
#print axioms RegularResponseRows.semi_special_compat_rowtwo
#print axioms RegularResponseRows.jordan_special_compat_rowone
end M3Atoms
