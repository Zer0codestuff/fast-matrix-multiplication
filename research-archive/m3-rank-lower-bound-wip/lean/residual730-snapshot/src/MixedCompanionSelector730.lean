import MixedSlotNative
import OutsideFourExact
import PlaneSelectorDirection
import Chart730Planes
/-! An exact-seven companion with a known old triple and an independent
outside quartet forces the same mixed old label in every dual selector
at the defining atom. The companion may be in a different cyclic or
reversed chart from the one used to derive the mixed quartet. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem exact_old_W_bank730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (t b:Fin 3→K) (ht:t≠0) (hb:b≠0) (L:Finset (Fin 21))
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=L) (h3:L.card=3):
    (∀i∈L,T.W i∈pointBank t)∧
      LinearIndependent K (fun i:{j // j∈L}=>T.W i.val):=by
  have he:activeU T.rotate.rotate L=pointBank t:=by
    rw [←hL]
    exact rankOne_support3_bank h.rotate.rotate t b ht hb (by simp) (by rwa [hL])
  constructor
  · intro j hj
    rw [←he]
    exact activeU_mem T.rotate.rotate L j hj
  · apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card {j // j∈L}=Module.finrank K (activeU T.rotate.rotate L)
    rw [Fintype.card_coe,he,pointBank_finrank t ht,h3,Fintype.card_fin]

theorem companion_mixed_selector730
    {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r t0 b0 t1:Fin 3→K) (ha:a≠0) (hr:r≠0) (ht0:t0≠0) (hb0:b0≠0) (ht1:t1≠0)
    (htline:K∙t0≠K∙t1)
    (I₀ L O:Finset (Fin 21)) (h7:I₀.card=7) (hplane:I₀=plane730 T r)
    (hl3:L.card=3) (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t0 b0)=L)
    (hun:I₀=L∪O) (hd:Disjoint L O) (l:{j // j∈L})
    (hWO:∀i∈O,T.W i∈pointBank t1⊔K∙T.W l.val)
    (hO:LinearIndependent K (fun i:{j // j∈O}=>T.W i.val))
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (q:Fin 3→K) (hq:q≠0) (X:Fin 21) (hX:X∈activeSlice T (Matrix.vecMulVec a r))
    (hV:T.V X=Matrix.vecMulVec q r)
    (hno:∀H,CAtom T.rotate H→X∉H):
    ∃p:Fin 3→K,p≠0∧T.alpha (Matrix.vecMulVec q p) l.val≠0∧
      ∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0:=by
  classical
  have hI₀:∀i∈I₀,wRow T r i=0:=by intro i hi;rw [hplane,mem_plane730] at hi;exact hi
  have hn:∀i∈Finset.univ\I₀,wRow T r i≠0:=by
    intro i hi hz
    exact (Finset.mem_sdiff.mp hi).2 (by rw [hplane,mem_plane730];exact hz)
  obtain ⟨p,hp,hα,hs⟩:=exact_seven_selector_literal_col h (by simp) a r q ha hr hq h3
    I₀ h7 hI₀ hn X hX hV
  obtain ⟨hWL,hLI⟩:=exact_old_W_bank730 h t0 b0 ht0 hb0 L hL hl3
  have hpoint:T.V X∈pointBank q:=by
    rw [hV]
    intro j
    exact Submodule.mem_span_singleton.mpr ⟨r j,by funext i;simp [Matrix.col,Matrix.vecMulVec_apply,mul_comm]⟩
  have hs':∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi
    have hh : i≠X∧i∉L∪O:=by simpa using hi
    exact hs i (by rw [hun];exact hh.2) hh.1
  have hnot:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3:=by
    intro hh
    have hat:CAtom T.rotate (activeSlice T.rotate (Matrix.vecMulVec q p)):=⟨hh,q,p,hq,hp,rfl⟩
    exact hno _ hat (by simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and];change T.alpha (Matrix.vecMulVec q p) X≠0;rw [hα];exact one_ne_zero)
  have hal:=mixed_selector_forces_slot h (by simp) q p t0 t1 hq hp L O l X hd
    (pointBank_disjoint_of_distinct _ _ ht0 ht1 htline) hWL hWO hLI hO hpoint hs' hnot
  exact ⟨p,hp,hal,hs⟩

#print axioms exact_old_W_bank730
#print axioms companion_mixed_selector730
end M3Low223
