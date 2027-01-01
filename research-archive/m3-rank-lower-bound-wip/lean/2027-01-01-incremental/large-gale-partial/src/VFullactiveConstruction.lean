import GaleFactorDirections

/-! Build the literal full-active V Gale group directly from a
one-dimensional restriction of the native relation space, with
nowhere-zero coordinates. The four physical factor directions are
consequences of the two exact incoming code containments. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse
local notation "TPlus" => M3Foundation.TwoTriangle.plusStar
local notation "TMinus" => M3Foundation.TwoTriangle.minusStar

structure VActive (D:ExactTriangleChart K) (J:Finset (Fin 10)) :Prop where
  topU:∀i∈J,maskEval (TFwd (D.C.x 5)) (D.R.U i)≠0
  topW:∀i∈J,maskEval (TRev (D.C.x 1)) (D.R.W i)≠0
  starU:∀i∈J,maskEval TMinus (D.R.U i)≠0
  starW:∀i∈J,maskEval TPlus (D.R.W i)≠0

noncomputable def VFullactiveGroup.ofGale (hJ:J.Nonempty) (A:VActive D J)
    (lam:{i // i∈J}→K) (hlam:∀i,lam i≠0) (hG:(relationSpace D.R.V).map (restrictWord J)=K∙lam):
    VFullactiveGroup D J:=by
  classical
  let base:{i // i∈J}:=⟨Classical.choose hJ,Classical.choose_spec hJ⟩
  let U:=fun i=>maskEval (TFwd (D.C.x 5)) (D.R.U i)
  let W:=fun i=>maskEval (TRev (D.C.x 1)) (D.R.W i)
  let Um:=fun i=>maskEval TMinus (D.R.U i)
  let Wp:=fun i=>maskEval TPlus (D.R.W i)
  have hf:∀p q,pairWord U Wp p q∈relationSpace D.R.V:=by
    intro p q
    exact D.codeVf_le (Submodule.subset_span ⟨(p,q),rfl⟩)
  have hr:∀p q,pairWord W Um p q∈relationSpace D.R.V:=by
    intro p q
    exact D.codeVr_le (Submodule.subset_span ⟨(p,q),rfl⟩)
  have hf' (i:{i // i∈J}):U i∈K∙U base ∧ Wp i∈K∙Wp base:=
    pair_same_directions _ J lam hG hlam U Wp hf i base (A.topU _ base.property) (A.starW _ base.property)
  have hr' (i:{i // i∈J}):W i∈K∙W base ∧ Um i∈K∙Um base:=
    pair_same_directions _ J lam hG hlam W Um hr i base (A.topW _ base.property) (A.starU _ base.property)
  exact ⟨lam,hlam,hG,Wp base,Um base,A.starW _ base.property,A.starU _ base.property,U base,W base,
    fun i hi=>(hf' ⟨i,hi⟩).2,fun i hi=>(hr' ⟨i,hi⟩).2,
    fun i hi=>(hf' ⟨i,hi⟩).1,fun i hi=>(hr' ⟨i,hi⟩).1,A.topU,A.topW⟩

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

include G in
theorem triple_pure_U (hJ:J.card=3):∀i∈J,D.R.U i 1 0=0:=by
  have hn:J.Nonempty:=Finset.card_pos.mp (by omega)
  have h:=((G.fullactive_group_cap hn).2 hJ).1
  intro i hi
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (G.topU i hi)
  have he:=congrFun hc (0:Fin 2)
  simpa [Pi.smul_apply,smul_eq_mul,h,maskEval,M3Foundation.TwoTriangle.forward,M3Foundation.TwoTriangle.ev_coord] using he.symm

include G in
theorem triple_pure_W (hJ:J.card=3):∀i∈J,D.R.W i 1 0=0:=by
  have hn:J.Nonempty:=Finset.card_pos.mp (by omega)
  have h:=((G.fullactive_group_cap hn).2 hJ).2
  intro i hi
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (G.topW i hi)
  have he:=congrFun hc (0:Fin 2)
  simpa [Pi.smul_apply,smul_eq_mul,h,maskEval,M3Foundation.TwoTriangle.reverse,M3Foundation.TwoTriangle.ev_coord] using he.symm

include G in
theorem two_disjoint_triples_impossible {L:Finset (Fin 10)} (H:VFullactiveGroup D L)
    (hJ:J.card=3) (hL:L.card=3) (hd:Disjoint J L):False:=by
  have hcap:=D.pure_U_cap (J∪L) (by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · exact G.triple_pure_U hJ i hi
    · exact H.triple_pure_U hL i hi)
  rw [Finset.card_union_of_disjoint hd,hJ,hL] at hcap
  omega

end VFullactiveGroup
#print axioms VFullactiveGroup.ofGale
#print axioms VFullactiveGroup.triple_pure_U
#print axioms VFullactiveGroup.two_disjoint_triples_impossible
end M3TwoTriangle
