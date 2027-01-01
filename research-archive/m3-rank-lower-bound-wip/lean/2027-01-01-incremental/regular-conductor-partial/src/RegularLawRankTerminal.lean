import RegularLawLiteralRank
import SingularResponseCorePack
/-! Independent m,n branch of the special common-zero semisimple chart.
The literal row-pair bank has rank at most three, and the common
kernel contributes at most one full physical column point bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem rowPairMap_kernel_le_point (k r:Fin 3→K) (hk:k≠0) (hr:r∉K∙k):
    ∃ a:Fin 3→K,a≠0∧(rowPairMap k r).ker≤pointBank a:=by
  obtain ⟨a,ha,hA⟩:=two_annihilator_ray k r hk hr
  refine ⟨a,ha,fun M hM j=>?_⟩
  have he:=LinearMap.mem_ker.mp hM
  apply hA
  · have hh:=congrFun he (Sum.inl j)
    change Matrix.vecMul k M j=0 at hh
    exact hh
  · have hh:=congrFun he (Sum.inr j)
    change Matrix.vecMul r M j=0 at hh
    exact hh

theorem rowPairMap_literal_six
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (H:Finset I) (k r:Fin 3→K) (hk:k≠0) (hr:r∉K∙k)
    (hrank:Module.finrank K ↥((retainedRowProbe T H k).range⊔(retainedRowProbe T H r).range)≤3):
    Module.finrank K (labelSpan (K:=K) T.U H)≤6:=by
  let E:=labelSpan (K:=K) T.U H
  let F:=rowPairMap k r
  obtain ⟨a,ha,haF⟩:=rowPairMap_kernel_le_point k r hk hr
  have hdim:=finrank_map_inf_ker E F
  have hkernel:Module.finrank K ↥(E⊓F.ker)≤3:=by
    have hle:E⊓F.ker≤pointBank a:=inf_le_right.trans haF
    have hh:=Submodule.finrank_mono hle
    rw [pointBank_finrank a ha,Fintype.card_fin] at hh
    exact hh
  have hR:=rowPairMap_literal_rank_le T H k r hrank
  change Module.finrank K (E.map F)≤3 at hR
  change Module.finrank K E≤6
  omega

theorem independent_mn_literal_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hi:Fintype.card I≤21)
    (H:Finset I) (hH:13≤H.card) (eta k r v:Fin 3→K) (hk:k≠0) (hr:r∉K∙k) (hv:v≠0)
    (hgen:PairQuotientGeneric eta (retainedRowProbe T H k) (retainedRowProbe T H r) (retainedRowProbe T H k v))
    (hzero:retainedRowProbe T H r v=0)
    (he:∃ c d:K,retainedRowProbe T H k eta=c•retainedRowProbe T H r eta+d•retainedRowProbe T H k v):False:=by
  let P:=retainedRowProbe T H k
  let Q:=retainedRowProbe T H r
  let t:=P v
  have hQdim:Module.finrank K Q.range≤2:=by
    have hker:Q.ker≠⊥:=by
      intro hz;apply hv
      have hh:v∈Q.ker:=hzero
      rwa [hz,Submodule.mem_bot] at hh
    have hd0:0<Module.finrank K Q.ker:=Nat.pos_of_ne_zero (fun he=>hker (Submodule.finrank_eq_zero.mp he))
    have hh:=Q.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  obtain ⟨c,d,hc⟩:=he
  have hdep:PairLineRelation (P eta) (Q eta) t:=by
    refine ⟨![1,-c],by intro hz;have hh:=congrFun hz 0;simp at hh,?_⟩
    refine Submodule.mem_span_singleton.mpr ⟨d,?_⟩
    change d•t=1•P eta+(-c)•Q eta
    rw [one_smul,neg_smul,hc];abel
  have hdepAll:∀ x,¬LinearIndependent K ![(K∙t).mkQ (P x),(K∙t).mkQ (Q x)]:=
    fun x=>(pairLineRelation_iff_quotient_dependent _ _ _).mp (hgen.2.2 hdep x)
  have hkill:(K∙t).mkQ.comp Q=0→(K∙t).mkQ.comp P=0:=by
    intro hz
    have hQe:Q eta∈K∙t:=by
      rw [←Submodule.ker_mkQ (K∙t)]
      change ((K∙t).mkQ.comp Q) eta=0
      rw [hz]
      rfl
    have hPe:P eta∈K∙t:=by
      rw [hc]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hQe) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t))
    apply LinearMap.ext
    intro x
    have hh:=hgen.1 hPe x
    rw [←Submodule.ker_mkQ (K∙t)] at hh
    exact hh
  have hR:=pair_maps_combined_rank_le_three P Q t hQdim hkill hdepAll
  have h6:=rowPairMap_literal_six T H k r hk hr hR
  have hh:=literalSixCapacity_U h hi H h6
  omega

#print axioms independent_mn_literal_impossible
end M3Atoms
