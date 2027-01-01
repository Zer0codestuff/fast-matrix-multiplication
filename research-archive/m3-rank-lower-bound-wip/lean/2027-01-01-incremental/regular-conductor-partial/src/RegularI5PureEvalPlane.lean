import RegularI5OneOldMoment
import GenericEvalCapacityConnector
/-! An active right group whose U span has rank two but whose exterior
row bank has rank one cannot have a single generic evaluation ray.
Two independent evaluation directions force the old-lift normal to
the common-row relation input. This also applies to the exceptional
three-label group in the repaired inactive case. -/
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem group_eval_not_single_ray_of_exterior_rank_one
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I) (eta k:Fin 3→K)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta) (hNZ:∀ i,(T.U i).mulVec eta≠0)
    (hExt:∀ i∈J,Matrix.vecMul k (T.U i)≠0)
    (hU:2≤Module.finrank K (labelSpan (K:=K) T.U J))
    (hP:Module.finrank K ((labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k))≤1):
    ∃ i∈J,∃ j∈J,(T.U j).mulVec eta∉K∙(T.U i).mulVec eta:=by
  classical
  by_contra! hBad
  obtain ⟨i0,hi0⟩:J.Nonempty:=by
    by_contra hn
    have hBot:labelSpan (K:=K) T.U J=⊥:=by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact False.elim (hn ⟨i.val,i.property⟩)
      · exact bot_le
    rw [hBot,finrank_bot] at hU
    omega
  let a:=(T.U i0).mulVec eta
  have ha:a≠0:=hNZ i0
  have hnon:∃ j∈J,T.U j∉K∙T.U i0:=by
    by_contra! hh
    have hl:labelSpan (K:=K) T.U J≤K∙T.U i0:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hh i.val i.property)
    have hdim:Module.finrank K (labelSpan (K:=K) T.U J)≤1:=(Submodule.finrank_mono hl).trans ((finrank_span_le_card _).trans (by simp))
    omega
  obtain ⟨i1,hi1,h1⟩:=hnon
  have hcol(j:I)(hj:j∈J):∀ p q,a p*((T.U j).mulVec eta q)=a q*((T.U j).mulVec eta p):=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hBad i0 hi0 j hj)
    rw [←hc]
    intro p q
    simp [Pi.smul_apply,smul_eq_mul]
    ring
  have hp0:=generic_pair_nonproportional_column T.U eta hgen i0 i1 ha (hcol i1 hi1)
    (fun ⟨c,hc⟩=>h1 (Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩))
  have hPoint(j:I)(hj:j∈J):T.U j∈pointBank a:=by
    by_cases hprop:∃ c:K,T.U j=c•T.U i0
    · obtain ⟨c,hc⟩:=hprop
      rw [hc]
      exact Submodule.smul_mem _ _ hp0.1
    · exact (generic_pair_nonproportional_column T.U eta hgen i0 j ha (hcol j hj) hprop).2
  have hka:dotProduct k a≠0:=by
    intro he
    obtain ⟨r,hr⟩:=pointBank_outer_exists a (T.U i0) hp0.1
    exact hExt i0 hi0 (by rw [hr,Matrix.vecMul_vecMulVec,he,zero_smul])
  let U:=labelSpan (K:=K) T.U J
  have hUP:U≤pointBank a:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hPoint i.val i.property)
  have hInj:Function.Injective ((leftApply (Q:=Fin 3) k).domRestrict U):=by
    intro x y he
    apply Subtype.ext
    obtain ⟨r,hr⟩:=pointBank_outer_exists a x.val (hUP x.property)
    obtain ⟨s,hs⟩:=pointBank_outer_exists a y.val (hUP y.property)
    change leftApply (Q:=Fin 3) k x.val=leftApply k y.val at he
    rw [leftApply_eq_vecMul,leftApply_eq_vecMul] at he
    rw [hr,hs,Matrix.vecMul_vecMulVec,Matrix.vecMul_vecMulVec] at he
    rw [hr,hs,smul_right_injective _ hka he]
  have hdim:=LinearMap.finrank_range_of_inj hInj
  rw [LinearMap.range_domRestrict] at hdim
  change 2≤Module.finrank K U at hU
  change Module.finrank K (U.map (leftApply (Q:=Fin 3) k))≤1 at hP
  omega

theorem old_moment_lift_in_relation_line
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G J:Finset I) (hJG:J⊆G)
    (eta u k theta v t:Fin 3→K) (hu:u≠0)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hJ:∀ i∈J,T.maskLin eta u i=0)
    (hEval:∃ i∈J,∃ j∈J,(T.U j).mulVec eta∉K∙(T.U i).mulVec eta)
    (hNZ:∀ i,(T.U i).mulVec eta≠0)
    (hL:∀ i∈G,T.maskLin eta u i*T.alpha (Matrix.vecMulVec theta v) i=T.maskLin eta k i*T.maskLin eta t i):
    t∈K∙u:=by
  obtain ⟨i,hi,j,hj,hij⟩:=hEval
  have ht(l:I)(hl:l∈J):T.maskLin eta t l=0:=by
    have hh:=hL l (hJG hl)
    rw [hJ l hl,zero_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hm l (hJG hl))
  let x:=(T.U i).mulVec eta
  let y:=(T.U j).mulVec eta
  have hXu:dotProduct x u=0:=by rw [dotProduct_comm,←T.maskLin_dot];exact hJ i hi
  have hYu:dotProduct y u=0:=by rw [dotProduct_comm,←T.maskLin_dot];exact hJ j hj
  have hSpan:=pair_span_eq_ann x y u (hNZ i) hij hu hXu hYu
  rw [←laneAnnihilator_twice (K∙u)]
  apply (Submodule.mem_dualAnnihilator (dotLin t)).mpr
  intro w hw
  have he:laneAnnihilator (K∙u)=(dotLin u).ker:=by
    ext z
    constructor
    · intro hz
      have hh:dotProduct z u=0:=(Submodule.mem_dualAnnihilator (dotLin z)).mp hz u (Submodule.mem_span_singleton_self u)
      rw [←dotProduct_comm] at hh
      exact LinearMap.mem_ker.mpr hh
    · intro hz
      apply (Submodule.mem_dualAnnihilator (dotLin z)).mpr
      intro q hq
      obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hq
      change dotProduct z q=0
      have hh:dotProduct u z=0:=LinearMap.mem_ker.mp hz
      rw [←ha,dotProduct_smul,dotProduct_comm z u,hh,smul_zero]
  rw [he,←hSpan] at hw
  obtain ⟨b,hb,c,hc,hbc⟩:=Submodule.mem_sup.mp hw
  obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp hb
  obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hc
  change dotProduct t w=0
  rw [←hbc,←hr,←hs,dotProduct_add,dotProduct_smul,dotProduct_smul]
  have hx:dotProduct t x=0:=by rw [←T.maskLin_dot];exact ht i hi
  have hy:dotProduct t y=0:=by rw [←T.maskLin_dot];exact ht j hj
  rw [hx,hy,smul_zero,smul_zero,add_zero]

#print axioms group_eval_not_single_ray_of_exterior_rank_one
#print axioms old_moment_lift_in_relation_line
end M3Atoms
