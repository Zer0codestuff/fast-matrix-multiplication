import MixedSlotNative
import MixedSlotProportional
/-! Full projected coefficient identities for a dual-X mixed exact7
selector. The projected quartet coefficients are common scalar multiples
of the mixed old coefficient, derived without quotient coordinates. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem mixed_projected_relations730 {T:Tape3 (K:=K) (I:=I)} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (q p t0 tStar:V3 (K:=K)) (hq:q≠0) (hp:p≠0)
    (j0:Fin 3) (hq0:q j0≠0)
    (L O:Finset I) (l:{i // i∈L}) (X:I) (hd:Disjoint L O)
    (hdisj:Disjoint (pointBank (Q:=Fin 3) t0) (pointBank tStar))
    (hWL:∀i∈L,T.W i∈pointBank t0)
    (hWO:∀i∈O,T.W i∈pointBank tStar⊔K∙T.W l.val)
    (hL:LinearIndependent K (fun i:{i // i∈L}=>T.W i.val))
    (hO:LinearIndependent K (fun i:{i // i∈O}=>T.W i.val))
    (hX:T.V X∈pointBank q)
    (hs:∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (hno:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3) :
    let k:=T.alpha (Matrix.vecMulVec q p)
    (∃ j s,k l.val*crossCol q j0 j s (T.V l.val)≠0) ∧
    (∀ i:{i // i∈L},i≠l→∀j s,k i.val*crossCol q j0 j s (T.V i.val)=0) ∧
    ∃ w:{i // i∈O}→K,∀ i j s,
      k i.val*crossCol q j0 j s (T.V i.val)=w i*(k l.val*crossCol q j0 j s (T.V l.val)) := by
  classical
  let k:=T.alpha (Matrix.vecMulVec q p)
  let f:Fin 3→Fin 3→I→K:=fun j s i=>k i*crossCol q j0 j s (T.V i)
  have hsz (j s:Fin 3) :∀i∉L∪O,f j s i=0:=by
    intro i hi
    by_cases hix:i=X
    · subst i; simp [f,crossCol_point_zero q _ hX]
    · have hnot:i∉insert X (L∪O):=by simp [hix,hi]
      change k i*crossCol q j0 j s (T.V i)=0
      rw [show k i=0 from hs i hnot,zero_mul]
  have hsum(j s:Fin 3):
      (∑i:{a // a∈L},f j s i.val • T.W i.val)+
      (∑i:{a // a∈O},f j s i.val • T.W i.val)=0:=by
    have eL : (∑ i∈L,f j s i • T.W i)=(∑i:{a // a∈L},f j s i.val • T.W i.val):=
      Finset.sum_subtype L (fun _=>Iff.rfl) (fun i:I=>f j s i • T.W i)
    have eO : (∑ i∈O,f j s i • T.W i)=(∑i:{a // a∈O},f j s i.val • T.W i.val):=
      Finset.sum_subtype O (fun _=>Iff.rfl) (fun i:I=>f j s i • T.W i)
    rw [←eL,←eO,←Finset.sum_union hd]
    have he:∑ i∈L∪O,f j s i • T.W i=∑i,f j s i • T.W i:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hnot
      simp [hsz j s i hnot]
    rw [he]
    exact native_crossCol_zero h q p j0 j s
  have hex:∃j s,f j s l.val≠0:=by
    by_contra hn
    have hf0:∀j s i,f j s i=0:=by
      intro j s i
      have hfl:f j s l.val=0:=by by_contra hz;exact hn ⟨j,s,hz⟩
      obtain ⟨hfl',hfo'⟩:=mixed_bank_no_cancel
        (fun a:{i // i∈L}=>T.W a.val) (fun a:{i // i∈O}=>T.W a.val) l
        (pointBank t0) (pointBank tStar) hdisj
        (fun a=>hWL a.val a.property) (fun a=>hWO a.val a.property) hL hO
        (fun a=>f j s a.val) (fun a=>f j s a.val) hfl (hsum j s)
      by_cases hiL:i∈L
      · exact congrFun hfl' ⟨i,hiL⟩
      · by_cases hiO:i∈O
        · exact congrFun hfo' ⟨i,hiO⟩
        · exact hsz j s i (by simp [hiL,hiO])
    apply hno
    have hlow:=rankOne_support_mass h.rotate q p hq hp
    have hup:=exact_point_capacity3 h.rotate hI q hq (activeSlice T.rotate (Matrix.vecMulVec q p)) (by
      intro i hi
      have hk:k i≠0:=by simpa [k,activeSlice,MatrixTape.alpha] using hi
      exact crossCol_zero_point q (T.V i) j0 hq0 (fun j s=>
        (mul_eq_zero.mp (hf0 j s i)).resolve_left hk))
    simpa using le_antisymm hup hlow
  obtain ⟨j1,s1,hn⟩:=hex
  refine ⟨⟨j1,s1,hn⟩,?_,?_⟩
  · intro i hi j s
    exact mixed_bank_old_only
      (fun a:{i // i∈L}=>T.W a.val) (fun a:{i // i∈O}=>T.W a.val) l
      (pointBank t0) (pointBank tStar) hdisj
      (fun a=>hWL a.val a.property) (fun a=>hWO a.val a.property) hL
      (fun a=>f j s a.val) (fun a=>f j s a.val) (hsum j s) i hi
  · refine ⟨fun i=>f j1 s1 i.val/f j1 s1 l.val,?_⟩
    intro i j s
    have he:=mixed_bank_relation_ratio
      (fun a:{i // i∈L}=>T.W a.val) (fun a:{i // i∈O}=>T.W a.val) l
      (pointBank t0) (pointBank tStar) hdisj
      (fun a=>hWL a.val a.property) (fun a=>hWO a.val a.property) hL hO
      (fun a=>f j s a.val) (fun a=>f j1 s1 a.val)
      (fun a=>f j s a.val) (fun a=>f j1 s1 a.val) hn (hsum j s) (hsum j1 s1) i
    change f j s i.val=(f j1 s1 i.val/f j1 s1 l.val)*f j s l.val
    rw [he]
    ring

#print axioms mixed_projected_relations730
end M3Low223
