import RegularJSelectAtom
import RegularQ5MomentCancellation
/-! The selected opposite atom's inner column is in the common
row kernel f. Two independent original-word input products have
only the one extra label available, hence cannot both be nonzero. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem selected_opposite_atom_common_row_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k f:Fin 3→K) (G J:Finset I) (hJG:J⊆G) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (hJ:Eq (commonZeroLabels T eta G R.u R.v) J)
    (v r:Fin 3→K) (hr:r≠0) (e:I) (heG:e∉G)
    (hS:activeSlice T.rotate (Matrix.vecMulVec v r)⊆insert e J):dotProduct f v=0:=by
  classical
  let A:=Matrix.vecMulVec v r
  let B0:=(PartialRep T eta G hB R.u original).val
  let B1:=(PartialRep T eta G hB R.v original).val
  have hNative(B:Matrix (Fin 3) (Fin 3) K)(u:Fin 3→K)
      (hB':B=(PartialRep T eta G hB u original).val) (hu:∀ j∈J,T.maskLin eta u j=0):
      B*A=(T.alpha A e*T.beta B e)•T.W e:=by
    rw [←h.mul_eq A B,←Finset.sum_subset (Finset.singleton_subset_iff.mpr (Finset.mem_univ e)) (fun j _ hj=>by
      have he:j≠e:=by simpa using hj
      by_cases hJj:j∈J
      · have hb:=partialRep_beta T eta G hB u original ⟨j,hJG hJj⟩
        rw [hu j hJj,zero_mul,←hB'] at hb
        rw [hb,mul_zero,zero_smul]
      · have ha:T.alpha A j=0:=by
          by_contra hn
          exact (show j∉insert e J by simp [he,hJj]) (hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
        rw [ha,zero_mul,zero_smul])]
    simp
  have hu0(j:I)(hj:j∈J):T.maskLin eta R.u j=0:=by rw [←hJ] at hj;exact (Finset.mem_filter.mp hj).2.1
  have hv0(j:I)(hj:j∈J):T.maskLin eta R.v j=0:=by rw [←hJ] at hj;exact (Finset.mem_filter.mp hj).2.2
  have h0:=hNative B0 R.u rfl hu0
  have h1:=hNative B1 R.v rfl hv0
  change (PartialRep T eta G hB R.u original).val*A=_ at h0
  change (PartialRep T eta G hB R.v original).val*A=_ at h1
  rw [R.hU,show A=Matrix.vecMulVec v r from rfl,Matrix.vecMulVec_mul_vecMulVec] at h0
  rw [R.hV,show A=Matrix.vecMulVec v r from rfl,Matrix.vecMulVec_mul_vecMulVec] at h1
  by_contra hn
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hr
  let x:Fin 3→K:=fun p=>T.W e p q
  have hu' : R.u∈K∙x:=by
    have he:((dotProduct f v)*r q)•R.u=(T.alpha A e*T.beta B0 e)•x:=by
      funext p
      have hh:=congrFun (congrFun h0 p) q
      simpa [x,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hh
    have hne:dotProduct f v*r q≠0:=mul_ne_zero hn hq
    have hh:=(K∙x).smul_mem ((dotProduct f v)*r q)⁻¹ ((he.symm) ▸ Submodule.smul_mem (K∙x) _ (Submodule.mem_span_singleton_self x))
    rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at hh
  have hv' : R.v∈K∙x:=by
    have he:((dotProduct f v)*r q)•R.v=(T.alpha A e*T.beta B1 e)•x:=by
      funext p
      have hh:=congrFun (congrFun h1 p) q
      simpa [x,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using hh
    have hne:dotProduct f v*r q≠0:=mul_ne_zero hn hq
    have hh:=(K∙x).smul_mem ((dotProduct f v)*r q)⁻¹ ((he.symm) ▸ Submodule.smul_mem (K∙x) _ (Submodule.mem_span_singleton_self x))
    rwa [smul_smul,inv_mul_cancel₀ hne,one_smul] at hh
  have hx:x≠0:=by intro hz;rw [hz,Submodule.span_zero_singleton,Submodule.mem_bot] at hu';exact R.hu hu'
  have he:K∙R.u=K∙x:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu') (by rw [finrank_span_singleton R.hu,finrank_span_singleton hx])
  exact R.hv (he.symm ▸ hv')

theorem selected_opposite_atom_quotient_nonzero
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (v r rExtra:Fin 3→K) (e:I)
    (hrow:Matrix.vecMul r (T.U e)∈K∙rExtra)
    (he:e∈activeSlice T.rotate (Matrix.vecMulVec v r)):dotProduct rExtra v≠0:=by
  classical
  intro hz
  exact (Finset.mem_filter.mp he).2 (outer_alpha_zero_of_quotient_row T v r rExtra e hz hrow)

#print axioms selected_opposite_atom_common_row_zero
end M3Atoms
