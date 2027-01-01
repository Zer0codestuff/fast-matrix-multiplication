import RegularQ5CommonZero
import RegularLiteralSingleton
import GenericPairColumns
/-! Close the zero old-moment lift without any saturated-plane
classification: a generic ray's pairwise coincidence specializes
to the fixed probe theta, so a nonzero row in ann(a) annihilates all
literal probe vectors on the common-zero labels. Native cancellation
with one fixed special second response is then impossible. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem common_zero_probe_vectors_one_line
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta theta u v:Fin 3→K)
    (hu:u≠0) (hv:v∉K∙u) (hdir:MMRank.MatrixDirectionGeneric T.U eta) (G:Finset I):
    ∃ b:Fin 3→K,∀ i∈commonZeroLabels T eta G u v,(T.U i).mulVec theta∈K∙b:=by
  classical
  let J:=commonZeroLabels T eta G u v
  obtain ⟨a,ha,hA⟩:=two_annihilator_ray u v hu hv
  have hRay(i:I)(hi:i∈J):(T.U i).mulVec eta∈K∙a:=
    hA _ (by rw [←T.maskLin_dot];exact (Finset.mem_filter.mp hi).2.1)
      (by rw [←T.maskLin_dot];exact (Finset.mem_filter.mp hi).2.2)
  by_cases hn:∃ i∈J,(T.U i).mulVec theta≠0
  · obtain ⟨i0,hi0,hb⟩:=hn
    refine ⟨(T.U i0).mulVec theta,fun i hi=>?_⟩
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hRay i0 hi0)
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (hRay i hi)
    have hcol:∀ p q,(T.U i0).mulVec eta p*(T.U i).mulVec eta q=(T.U i0).mulVec eta q*(T.U i).mulVec eta p:=by
      intro p q
      rw [←hc,←hd]
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    obtain ⟨t,ht⟩:=MMRank.exists_smul_of_cross_products_zero ((T.U i0).mulVec theta) ((T.U i).mulVec theta) hb
      (fun p q=>sub_eq_zero.mpr (hdir i0 i hcol theta p q))
    rw [ht]
    exact (K∙(T.U i0).mulVec theta).smul_mem _ (Submodule.mem_span_singleton_self _)
  · push Not at hn
    exact ⟨0,fun i hi=>by rw [hn i hi];exact Submodule.zero_mem _⟩

theorem nonzero_row_ann_two_vectors (a b:Fin 3→K) (ha:a≠0):
    ∃ w:(dotLin a).ker,w≠0∧dotProduct w.val b=0:=by
  let F:=(dotLin b).domRestrict ((dotLin a).ker)
  have hD:Module.finrank K ((dotLin a).ker)=2:=dotLin_kernel_finrank_two a ha
  have hF:Module.finrank K F.range≤1:=by simpa using Submodule.finrank_le F.range
  have hd:=F.finrank_range_add_finrank_ker
  have hne:F.ker≠⊥:=by intro he;rw [he,finrank_bot,hD] at hd;omega
  obtain ⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).mp hne
  refine ⟨w,hw0,?_⟩
  rw [dotProduct_comm]
  exact LinearMap.mem_ker.mp hw

theorem old_moment_zero_lift_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta u v g:Fin 3→K) (ha:a≠0) (hk:k≠0) (hu:u≠0) (hv:v∉K∙u)
    (hg:dotProduct g theta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G)
    (hrel:∀ i:G,T.maskLin eta u i.val*other.val i=T.maskLin eta v i.val*original.val i)
    (hG:(PartialRep T eta G hB k original).val=Matrix.vecMulVec k g)
    (hA:∀ w:(dotLin a).ker,∀ i∉G,T.alpha (Matrix.vecMulVec theta w.val) i=0)
    (hOld:∀ w:(dotLin a).ker,∀ i:G,T.maskLin eta u i.val*T.alpha (Matrix.vecMulVec theta w.val) i.val=0)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta):False:=by
  classical
  let J:=commonZeroLabels T eta G u v
  obtain ⟨b,hb⟩:=common_zero_probe_vectors_one_line T eta theta u v hu hv hdir G
  obtain ⟨w,hw,hwb⟩:=nonzero_row_ann_two_vectors a b ha
  let A:=Matrix.vecMulVec theta w.val
  let B:=(PartialRep T eta G hB k original).val
  have hZero:∀ i,T.alpha A i*T.beta B i=0:=by
    intro i
    by_cases hI:i∈G
    · by_cases hm:T.maskLin eta u i=0
      · by_cases hn:T.maskLin eta v i=0
        · have hiJ:i∈J:=Finset.mem_filter.mpr ⟨hI,hm,hn⟩
          obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hb i hiJ)
          have he:T.alpha A i=0:=by
            change T.alpha (Matrix.vecMulVec theta w.val) i=0
            rw [alpha_outer_eval,←Matrix.dotProduct_mulVec,←hc,dotProduct_smul,hwb,smul_zero]
          rw [he,zero_mul]
        · have hr:=hrel ⟨i,hI⟩
          rw [hm,zero_mul] at hr
          have hr0:original.val ⟨i,hI⟩=0:=(mul_eq_zero.mp hr.symm).resolve_left hn
          change T.alpha A i*T.beta (PartialRep T eta G hB k original).val i=0
          rw [partialRep_beta T eta G hB k original ⟨i,hI⟩,hr0,mul_zero,mul_zero]
      · have he:T.alpha A i=0:=(mul_eq_zero.mp (hOld w ⟨i,hI⟩)).resolve_left hm
        rw [he,zero_mul]
    · rw [hA w i hI,zero_mul]
  have hBA:B*A=0:=by
    rw [←h.mul_eq A B]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hZero i,zero_smul]
  change (PartialRep T eta G hB k original).val*Matrix.vecMulVec theta w.val=0 at hBA
  rw [hG,Matrix.mul_vecMulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,Matrix.smul_vecMulVec] at hBA
  have hw0:w.val≠0:=fun he=>hw (Subtype.ext he)
  exact outer_row_vec_ne_zero k w.val hk hw0 ((smul_eq_zero.mp hBA).resolve_left hg)

#print axioms common_zero_probe_vectors_one_line
#print axioms nonzero_row_ann_two_vectors
#print axioms old_moment_zero_lift_impossible
end M3Atoms
