import RegularQ5MomentCancellation
import RegularCommonZeroLinear
/-! If the common-zero set were empty, a nonzero extra moment row
whose response lies in the relation plane immediately contradicts
native output. If nonempty, every extra moment row has this property
and the common-zero W bank contains the entire special two-plane. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem q5_common_zero_nonempty_and_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (eta a k theta f:Fin 3→K) (ha:a≠0) (hk:k≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (other original:partialSecondConductor T eta G) (R:RegularCommonRowRelation T eta G hB other original f)
    (L:(dotLin a).ker→ₗ[K](Fin 3→K))
    (hL:∀ v:(dotLin a).ker,∀ i:G,T.maskLin eta R.u i.val*T.alpha (Matrix.vecMulVec theta v.val) i.val=
        T.maskLin eta k i.val*T.maskLin eta (L v) i.val)
    (hm:∀ i∈G,T.maskLin eta k i≠0)
    (hzero:∀ w:partialSecondConductor T eta G,∀ i∉G,T.beta (PartialRep T eta G hB k w).val i=0)
    (hA:∀ v:(dotLin a).ker,∀ i∉G,T.alpha (Matrix.vecMulVec theta v.val) i=0)
    (t:Fin 3→K) (ht:(PartialRep T eta G hB t original).val.mulVec theta=k) :
    let J:=commonZeroLabels T eta G R.u R.v
    J.Nonempty∧∀ v:(dotLin a).ker,Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J:=by
  classical
  let J:=commonZeroLabels T eta G R.u R.v
  have hbank(v:(dotLin a).ker)(hv:L v∈(K∙R.u)⊔(K∙R.v)):Matrix.vecMulVec k v.val∈labelSpan (K:=K) T.W J:=by
    obtain ⟨x,hx,y,hy,he⟩:=Submodule.mem_sup.mp hv
    obtain ⟨l,hl⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨m,hm0⟩:=Submodule.mem_span_singleton.mp hy
    have hxy:L v=l•R.u+m•R.v:=by rw [hl,hm0,he]
    have hh:=common_row_zero_label_native_bank h eta a k theta f G hB other original R L hL hm hzero hA v l m hxy t
    rwa [ht] at hh
  have hJ:J.Nonempty:=by
    by_contra hn
    have he:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨v,hv0,hv⟩:=nonzero_input_into_relation_plane a R.u R.v ha R.hu R.hv L
    have hz:=hbank v hv
    rw [he] at hz
    have hbot:labelSpan (K:=K) T.W (∅:Finset I)=⊥:=by unfold labelSpan;simp
    rw [hbot,Submodule.mem_bot] at hz
    exact outer_row_vec_ne_zero k v.val hk (fun he=>hv0 (Subtype.ext he)) hz
  refine ⟨hJ,fun v=>hbank v ?_⟩
  obtain ⟨i,hi⟩:=hJ
  have hiG:i∈G:=(Finset.mem_filter.mp hi).1
  have hu0:T.maskLin eta R.u i=0:=(Finset.mem_filter.mp hi).2.1
  have hv0:T.maskLin eta R.v i=0:=(Finset.mem_filter.mp hi).2.2
  let b:Fin 3→K:=(T.U i).mulVec eta
  have hb:b≠0:=by intro hz;apply hm i hiG;rw [T.maskLin_dot];change dotProduct k b=0;rw [hz,dotProduct_zero]
  have hEq: (K∙R.u)⊔(K∙R.v)=(dotLin b).ker:=pair_span_eq_ann R.u R.v b R.hu R.hv hb (by rw [←T.maskLin_dot];exact hu0) (by rw [←T.maskLin_dot];exact hv0)
  rw [hEq]
  have hh:=hL v ⟨i,hiG⟩
  rw [hu0,zero_mul] at hh
  have hl:T.maskLin eta (L v) i=0:=(mul_eq_zero.mp hh.symm).resolve_left (hm i hiG)
  change dotProduct b (L v)=0
  rw [dotProduct_comm,←T.maskLin_dot]
  exact hl

#print axioms q5_common_zero_nonempty_and_bank
end M3Atoms
