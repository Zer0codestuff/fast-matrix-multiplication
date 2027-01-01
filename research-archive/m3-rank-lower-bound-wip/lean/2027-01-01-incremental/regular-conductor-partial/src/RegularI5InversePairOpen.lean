import RegularI5InactiveCapacity
import RegularI5InactiveTwoProbe
import GenericPairColumns
import RestrictedGenericPolynomial
import RegularI5InactiveTwoProbe
/-! Fixed source guard for common-image inactive labels. The
relative products with a literal invertible V factor are fixed on
the original tape. The resulting physical assertion is gauge
invariant, and avoids selecting a moving eigenline as a fixed
literal lift. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def FixedInversePairGeneric
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)(eta:Fin 3→K):Prop:=
  ∀ i j:I,IsUnit (T.V j).det→∀ x:Fin 3→K,x≠0→
    (T.V j).mulVec x∈K∙eta→(T.V i).mulVec x∈K∙eta→T.V i∈K∙T.V j

theorem identity_not_pointbank (x:Fin 3→K)(hx:x≠0):
    (1:Matrix (Fin 3) (Fin 3) K)∉pointBank x:=by
  intro he
  obtain ⟨r,hr⟩:=pointBank_outer_exists x _ he
  by_cases hr0:r=0
  · rw [hr0,Matrix.vecMulVec_zero] at hr
    exact one_ne_zero hr
  have hh:=dotLin_kernel_finrank_two r hr0
  have hK:(dotLin r).ker≠⊥:=by intro he;rw [he,finrank_bot] at hh;omega
  obtain ⟨u,hu,hu0⟩:=(Submodule.ne_bot_iff _).mp hK
  have hEq:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec u) hr
  rw [Matrix.one_mulVec,Matrix.vecMulVec_mulVec,op_smul_eq_smul,
    show dotProduct r u=0 from hu,zero_smul] at hEq
  exact hu0 hEq

theorem fixed_inverse_pair_open (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I):
    ∃ p:MvPolynomial (Fin 3) K,p≠0∧∀ eta,MvPolynomial.eval eta p≠0→eta≠0→FixedInversePairGeneric T eta:=by
  classical
  let A:Option (I×I)→Matrix (Fin 3) (Fin 3) K:=fun t=>match t with
    | none=>1
    | some (i,j)=>T.V i*(T.V j)⁻¹
  obtain ⟨p,hp,hgen⟩:=M3Foundation.polynomial_open_matrixDirectionGeneric A
  refine ⟨p,hp,fun eta he heta i j hj x hx hVj hVi=>?_⟩
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hVj
  have hs0:s≠0:=by
    intro hz
    rw [hz,zero_smul] at hs
    have hh:=congrArg (Matrix.mulVec (T.V j)⁻¹) hs
    rw [Matrix.mulVec_zero,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hj,Matrix.one_mulVec] at hh
    exact hx hh.symm
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hVi
  have hX:x=s•(T.V j)⁻¹.mulVec eta:=by
    have hh:=congrArg (Matrix.mulVec (T.V j)⁻¹) hs
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hj,Matrix.one_mulVec] at hh
    exact hh.symm
  have hEval:(A (some (i,j))).mulVec eta=(t/s)•eta:=by
    apply smul_right_injective (Fin 3→K) hs0
    change s•((A (some (i,j))).mulVec eta)=s•((t/s)•eta)
    rw [smul_smul,mul_comm s,div_mul_cancel₀ _ hs0]
    change s•((T.V i*(T.V j)⁻¹).mulVec eta)=_
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_smul,←hX,←ht]
  have hProp:∃ c:K,A (some (i,j))=c•A none:=by
    by_contra hn
    have hCol:=generic_pair_nonproportional_column A eta (hgen eta he) none (some (i,j))
      (by change (1:Matrix (Fin 3) (Fin 3) K).mulVec eta≠0;simpa using heta)
      (by intro a b;rw [hEval];simp [A,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul];ring) hn
    exact identity_not_pointbank eta heta (by simpa [A] using hCol.1)
  obtain ⟨c,hc⟩:=hProp
  refine Submodule.mem_span_singleton.mpr ⟨c,?_⟩
  change T.V i*(T.V j)⁻¹=c•(1:Matrix (Fin 3) (Fin 3) K) at hc
  have hh:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M*T.V j) hc
  rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hj,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at hh
  exact hh.symm

theorem FixedInversePairGeneric.rescaleU_gaugePS
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}{eta:Fin 3→K}
    (h:FixedInversePairGeneric T eta)(sc:I→K)(L Li R Ri:Matrix (Fin 3) (Fin 3) K)
    (hR:R*Ri=1)(hRi:Ri*R=1):
    FixedInversePairGeneric ((T.rescaleU sc).gaugePS L Li R Ri) eta:=by
  intro i j hj x hx hVj hVi
  change IsUnit (T.V j*R).det at hj
  rw [Matrix.det_mul] at hj
  have hJ:IsUnit (T.V j).det:=isUnit_of_mul_isUnit_left hj
  have hX:R.mulVec x≠0:=matrix_mulVec_nonzero_of_left_inverse R Ri hRi x hx
  change (T.V j*R).mulVec x∈K∙eta at hVj
  change (T.V i*R).mulVec x∈K∙eta at hVi
  rw [←Matrix.mulVec_mulVec] at hVj hVi
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (h i j hJ (R.mulVec x) hX hVj hVi)
  exact Submodule.mem_span_singleton.mpr ⟨t,by change t•(T.V j*R)=T.V i*R;rw [←Matrix.smul_mul,ht]⟩

theorem common_image_many_inactives_are_literal_kernel
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}(h:T.BrentExact){eta:Fin 3→K}(heta:eta≠0)
    (hi:Fintype.card I≤21)(hGen:InactiveColumnGeneric T.V eta)(hInv:FixedInversePairGeneric T eta)
    (b:Fin 3→K)(hb:b≠0)(Z:Finset I)(hZ:3≤Z.card)(hVnz:∀ i,T.V i≠0)
    (hProj:∀ i∈Z,(T.V i).mulVec b∈K∙eta):
    ∀ i∈Z,(T.V i).mulVec b=0:=by
  have hSing:∀ i∈Z,¬IsUnit (T.V i).det:=by
    intro j hj hJ
    have he:labelSpan (K:=K) T.V Z≤K∙T.V j:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hInv i.val j hJ b hb (hProj j hj) (hProj i.val i.property)
    have hdim:Module.finrank K (labelSpan (K:=K) T.V Z)≤1:=
      (Submodule.finrank_mono he).trans (by rw [finrank_span_singleton (hVnz j)])
    have hc:=literalLineCapacity_V h hi Z hdim
    omega
  intro i hiZ
  have hProper:(T.V i).mulVecLin.range≠⊤:=by
    intro he
    apply hSing i hiZ
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp he))
  have hnot:=hGen {i} (by rwa [inactiveVColumns_singleton_range])
  rw [inactiveVColumns_singleton_range] at hnot
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hProj i hiZ)
  by_contra hz
  have ha0:a≠0:=fun he=>hz (by rw [←ha,he,zero_smul])
  apply hnot
  refine ⟨a⁻¹•b,?_⟩
  change (T.V i).mulVec (a⁻¹•b)=eta
  rw [Matrix.mulVec_smul,←ha,smul_smul,inv_mul_cancel₀ ha0,one_smul]

#print axioms identity_not_pointbank
#print axioms fixed_inverse_pair_open
#print axioms FixedInversePairGeneric.rescaleU_gaugePS
#print axioms common_image_many_inactives_are_literal_kernel
end M3Atoms
