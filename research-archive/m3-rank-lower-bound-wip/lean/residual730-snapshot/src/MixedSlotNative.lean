import MixedSlotIndependent
import CapacityIntegration
import Mathlib.Tactic.FieldSimp
/-! Quotient-free native mixed-slot forcing. A cross-product projection
annihilates a chosen physical line; no quotient bases or generic arguments. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
abbrev V3 := Fin 3→K
abbrev M3 := Matrix (Fin 3) (Fin 3) K
abbrev Tape3 := MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

def crossCol (q:V3 (K:=K)) (j0 j s:Fin 3) (V:M3 (K:=K)) : K :=
  q j0*V j s-q j*V j0 s

theorem crossCol_point_zero (q:V3 (K:=K)) (V:M3 (K:=K))
    (h:V∈pointBank q) (j0 j s:Fin 3) :
    crossCol q j0 j s V=0 := by
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (h s)
  have he (k:Fin 3):V k s=a*q k := (congrFun ha k).symm
  simp [crossCol,he]
  ring

theorem crossCol_zero_point (q:V3 (K:=K)) (V:M3 (K:=K))
    (j0:Fin 3) (hq:q j0≠0)
    (h:∀j s,crossCol q j0 j s V=0) :
    V∈pointBank q := by
  intro s
  refine Submodule.mem_span_singleton.mpr ⟨V j0 s/q j0,?_⟩
  funext j
  change V j0 s/q j0*q j=V j s
  have he: q j0*V j s=q j*V j0 s := sub_eq_zero.mp (h j s)
  apply (mul_left_cancel₀ hq)
  calc
    q j0*(V j0 s/q j0*q j)=q j*V j0 s:=by field_simp
    _=q j0*V j s:=he.symm

theorem native_crossCol_zero {T:Tape3 (K:=K) (I:=I)} (h:T.BrentExact)
    (q p:V3 (K:=K)) (j0 j s:Fin 3) :
    ∑ i,(T.alpha (Matrix.vecMulVec q p) i*crossCol q j0 j s (T.V i)) • T.W i=0 := by
  let A:=Matrix.vecMulVec q p
  ext t u
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  have e0:=h.alpha_slice A j0 s t u
  have ej:=h.alpha_slice A j s t u
  have hh:
      (∑ i,T.alpha A i*crossCol q j0 j s (T.V i)*T.W i t u)=
      q j0*(∑ i,T.alpha A i*T.V i j s*T.W i t u)-
      q j*(∑ i,T.alpha A i*T.V i j0 s*T.W i t u) := by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold crossCol
    ring
  change (∑ i,T.alpha A i*crossCol q j0 j s (T.V i)*T.W i t u)=0
  rw [hh,ej,e0]
  by_cases hst:s=t <;> simp [hst,A,Matrix.vecMulVec_apply]
  ring

theorem mixed_selector_forces_slot {T:Tape3 (K:=K) (I:=I)} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (q p t0 tStar:V3 (K:=K)) (hq:q≠0) (hp:p≠0)
    (L O:Finset I) (l:{i // i∈L}) (X:I) (hd:Disjoint L O)
    (hdisj:Disjoint (pointBank (Q:=Fin 3) t0) (pointBank tStar))
    (hWL:∀i∈L,T.W i∈pointBank t0)
    (hWO:∀i∈O,T.W i∈pointBank tStar⊔K∙T.W l.val)
    (hL:LinearIndependent K (fun i:{i // i∈L}=>T.W i.val))
    (hO:LinearIndependent K (fun i:{i // i∈O}=>T.W i.val))
    (hX:T.V X∈pointBank q)
    (hs:∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (hno:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3) :
    T.alpha (Matrix.vecMulVec q p) l.val≠0 := by
  classical
  intro hlam
  obtain ⟨j0,hq0⟩:=M3Pointcap.exists_nonzero_coord hq
  let A:=Matrix.vecMulVec q p
  have hall (j s:Fin 3) (i:I):T.alpha A i*crossCol q j0 j s (T.V i)=0 := by
    let f:I→K:=fun a=>T.alpha A a*crossCol q j0 j s (T.V a)
    have hsz:∀a∉L∪O,f a=0 := by
      intro a ha
      by_cases hax:a=X
      · subst a; simp [f,crossCol_point_zero q _ hX]
      · have hh:a∉insert X (L∪O):=by simp [hax,ha]
        simp [f,A,hs a hh]
    have hn:=native_crossCol_zero h q p j0 j s
    have hh: (∑ a:{i // i∈L},f a.val • T.W a.val)+
        (∑ a:{i // i∈O},f a.val • T.W a.val)=0 := by
      have eL : (∑ a∈L,f a • T.W a)=(∑ a:{i // i∈L},f a.val • T.W a.val):=
        Finset.sum_subtype L (fun _=>Iff.rfl) (fun a:I=>f a • T.W a)
      have eO : (∑ a∈O,f a • T.W a)=(∑ a:{i // i∈O},f a.val • T.W a.val):=
        Finset.sum_subtype O (fun _=>Iff.rfl) (fun a:I=>f a • T.W a)
      rw [←eL,←eO,←Finset.sum_union hd]
      have hsum : (∑ a∈L∪O,f a • T.W a) = ∑ a,f a • T.W a := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a ha hnot
        simp [hsz a hnot]
      exact hsum.trans hn
    obtain ⟨hf,hg⟩ := mixed_bank_no_cancel
      (fun a:{i // i∈L}=>T.W a.val) (fun a:{i // i∈O}=>T.W a.val) l
      (pointBank t0) (pointBank tStar) hdisj
      (fun a=>hWL a.val a.property) (fun a=>hWO a.val a.property) hL hO
      (fun a=>f a.val) (fun a=>f a.val) (by simp [f,A,hlam]) hh
    by_cases hiL:i∈L
    · exact congrFun hf ⟨i,hiL⟩
    · by_cases hiO:i∈O
      · exact congrFun hg ⟨i,hiO⟩
      · exact hsz i (by simp [hiL,hiO])
  apply hno
  have hlow:=rankOne_support_mass h.rotate q p hq hp
  have hup:=exact_point_capacity3 h.rotate hI q hq (activeSlice T.rotate A) (by
    intro i hi
    have hia:T.alpha A i≠0 := by simpa [activeSlice,MatrixTape.alpha] using hi
    exact crossCol_zero_point q (T.V i) j0 hq0 (fun j s=>
      (mul_eq_zero.mp (hall j s i)).resolve_left hia))
  simpa [A] using le_antisymm hup hlow

#print axioms crossCol_point_zero
#print axioms crossCol_zero_point
#print axioms native_crossCol_zero
#print axioms mixed_selector_forces_slot
end M3Low223
