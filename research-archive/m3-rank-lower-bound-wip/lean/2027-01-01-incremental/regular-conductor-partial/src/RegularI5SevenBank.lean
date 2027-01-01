import RegularI5PureWLine
/-! Exact seven-label held banks once the pure right group is active
on the common-inner rank-one opposite test. The W bank is the
native rowpoint plus the pure special-column line plus one binary
responder line. This precise literal span, not merely a rank bound,
makes all other binary group selectors vanish on the seven labels. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem fzero_seven_bank_exact
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (theta w v:Fin 3→K) (hTheta:theta≠0) (hw:w∉K∙unitVec 2)
    (hv:v∉K∙theta)
    (J:Finset I) (hJA:J⊆activeSlice T.rotate (Matrix.vecMulVec theta (unitVec 2)))
    (i:I) (hiJ:i∈J)
    (hBinary:semiHalfLeft (T.W i)≠0)
    (hV:(T.V i).mulVec (unitVec 2)∈K∙v) (hV0:(T.V i).mulVec (unitVec 2)≠0)
    (hW:Matrix.vecMulVec (unitVec 2) w∈labelSpan (K:=K) T.W J)
    (h7:(activeSlice T.rotate (Matrix.vecMulVec theta (unitVec 2))).card≤7):
    let k:=unitVec (K:=K) 2
    let S:=activeSlice T.rotate (Matrix.vecMulVec theta k)
    S.card=7∧Module.finrank K (labelSpan (K:=K) T.V S)=5∧
      Module.finrank K (labelSpan (K:=K) T.W S)=5∧
      labelSpan (K:=K) T.W S=(rowOnlyBank (K∙k)⊔K∙Matrix.vecMulVec k w)⊔K∙T.W i ∧
      ∀ j∈S,semiHalfLeft (T.W j)∈K∙semiHalfLeft (T.W i):=by
  classical
  let k:=unitVec (K:=K) 2
  let S:=activeSlice T.rotate (Matrix.vecMulVec theta k)
  let W:=labelSpan (K:=K) T.W S
  let V:=labelSpan (K:=K) T.V S
  let R:=rowOnlyBank (P:=Fin 3) (K∙k)
  let M:=Matrix.vecMulVec k w
  let Z:=R⊔K∙M
  let H:=Z⊔K∙T.W i
  have hk:k≠0:=unitVec_nonzero 2
  have hR:R≤W:=M3TwoTriangle.rankOne_rowBank_le_activeV h.rotate theta k hTheta
  have hRd:Module.finrank K R=3:=by rw [rowOnlyBank_finrank,finrank_span_singleton hk,Fintype.card_fin,mul_one]
  have hM:M∈W:=by
    apply (show labelSpan (K:=K) T.W J≤W from Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact Submodule.subset_span ⟨⟨j.val,hJA j.property⟩,rfl⟩)) hW
  have hMN:M∉R:=by
    intro he
    apply hw
    have hh:=he 2
    have hrow:(fun q=>M 2 q)=w:=by funext q;simp [M,k,unitVec,Matrix.vecMulVec_apply]
    change (fun q=>M 2 q)∈K∙k at hh
    rwa [hrow] at hh
  have hZ:Z≤W:=sup_le hR ((Submodule.span_singleton_le_iff_mem _ _).mpr hM)
  have hZd:Module.finrank K Z=4:=by rw [Submodule.finrank_sup_span_singleton hMN,hRd]
  have hZeroR(A:Matrix (Fin 3) (Fin 3) K)(hA:A∈R):semiHalfLeft A=0:=by
    funext p
    have hhAx:∀i:Fin 2,semiAxes i≠2:=by intro i;fin_cases i <;>decide
    have he:=hhAx p.2
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hA (semiAxes p.1))
    have hh:=congrFun ht (semiAxes p.2)
    change A (semiAxes p.1) (semiAxes p.2)=0
    simpa [k,unitVec,Pi.smul_apply,Pi.single_apply,he] using hh.symm
  have hM0:semiHalfLeft M=0:=by
    funext p
    have hhAx:∀i:Fin 2,semiAxes i≠2:=by intro i;fin_cases i <;>decide
    have hn:=hhAx p.1
    simp [semiHalfLeft,M,k,unitVec,Pi.single_apply,hn,Matrix.vecMulVec_apply]
  have hZeroZ(A:Matrix (Fin 3) (Fin 3) K)(hA:A∈Z):semiHalfLeft A=0:=by
    obtain ⟨X,hX,Y,hY,rfl⟩:=Submodule.mem_sup.mp hA
    obtain ⟨t,rfl⟩:=Submodule.mem_span_singleton.mp hY
    rw [semiHalfLeft_eq,map_add,map_smul,map_add,map_smul,←semiHalfLeft_eq,←semiHalfLeft_eq,hZeroR X hX,hM0,smul_zero,add_zero]
  have hiZ:T.W i∉Z:=fun he=>hBinary (hZeroZ _ he)
  have hH:H≤W:=sup_le hZ ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨i,hJA hiJ⟩,rfl⟩))
  have hHd:Module.finrank K H=5:=by rw [Submodule.finrank_sup_span_singleton hiZ,hZd]
  have hW5:5≤Module.finrank K W:=hHd ▸ Submodule.finrank_mono hH
  have hVP:pointBank theta≤V:=pointBank_le_activeU h.rotate theta k hk
  have hVi:T.V i∈V:=Submodule.subset_span ⟨⟨i,hJA hiJ⟩,rfl⟩
  have hViN:T.V i∉pointBank theta:=by
    intro he
    obtain ⟨t,ht⟩:=pointBank_outer_exists theta (T.V i) he
    have hv':(T.V i).mulVec k∈K∙theta:=by rw [ht,Matrix.vecMulVec_mulVec,op_smul_eq_smul];exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hv0:v≠0:=fun he=>hv (he ▸ Submodule.zero_mem _)
    exact hv (same_nonzero_ray _ _ _ hV0 hv0 hV hv')
  have hV4:4≤Module.finrank K V:=by
    have hh:=Submodule.finrank_mono (sup_le hVP ((Submodule.span_singleton_le_iff_mem _ _).mpr hVi))
    rw [Submodule.finrank_sup_span_singleton hViN,pointBank_finrank theta hTheta,Fintype.card_fin] at hh
    exact hh
  obtain ⟨hS7,hV5',hW5'⟩:=rankOne_support_at_most_seven_ranks_exact h.rotate hi theta k hTheta hk h7 hV4 hW5
  change S.card=7 at hS7
  change Module.finrank K V=5 at hV5'
  change Module.finrank K W=5 at hW5'
  have hEq:H=W:=Submodule.eq_of_le_of_finrank_le hH (by omega)
  refine ⟨hS7,hV5',hW5',hEq.symm,?_⟩
  intro j hj
  have hmem:T.W j∈H:=hEq.symm ▸ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩:T.W j∈W)
  obtain ⟨X,hX,Y,hY,he⟩:=Submodule.mem_sup.mp hmem
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hY
  refine Submodule.mem_span_singleton.mpr ⟨t,?_⟩
  rw [←he,←ht,semiHalfLeft_eq (X+t•T.W i),map_add,map_smul,map_add,map_smul,←semiHalfLeft_eq,←semiHalfLeft_eq,hZeroZ _ hX,zero_add]

#print axioms fzero_seven_bank_exact
end M3Atoms
