import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-! Exactly five passive high groups remain when g≥10, at most
three low directions and at most two nonpassive responder directions,
and at most five high passive literal labels. Each is a singleton. -/
noncomputable section
namespace M3Integration
open Classical
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def highPassiveGroups (low resp:Finset J):Finset J:=Finset.univ\(low∪resp)

def highPassiveLabels (g:I→J) (active:Finset I) (low resp:Finset J):Finset I:=
  active.filter (fun i=>g i∈highPassiveGroups low resp)

theorem high_passive_count_exact
    (g:I→J) (active:Finset I) (low resp:Finset J)
    (hActive:∀j:J,∃i∈active,g i=j)
    (hJ:10≤Fintype.card J) (hLow:low.card≤3) (hResp:resp.card≤2)
    (hG:(highPassiveLabels g active low resp).card≤5):
    Fintype.card J=10∧(highPassiveGroups low resp).card=5∧
      (highPassiveLabels g active low resp).card=5∧
      ∀ j∈highPassiveGroups low resp,(active.filter fun i=>g i=j).card=1 := by
  let P:=highPassiveGroups low resp
  let G:=highPassiveLabels g active low resp
  have hP:P.card+(low∪resp).card=Fintype.card J:=by
    change (Finset.univ\(low∪resp)).card+(low∪resp).card=Fintype.card J
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
  have hLR:(low∪resp).card≤5:=(Finset.card_union_le _ _).trans (by omega)
  have hIm:G.image g=P:=by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,hi,hgi⟩:=hActive j
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hgi.symm ▸ hj⟩,hgi⟩
  have hPG:P.card≤G.card:=by rw [←hIm];exact Finset.card_image_le
  have hGc:G.card≤5:=hG
  have hPc:P.card=5:=by omega
  have hG5:G.card=5:=by omega
  have hInj:Set.InjOn g ↑G:=Finset.card_image_iff.mp (by rw [hIm,hPc,hG5])
  refine ⟨by omega,hPc,hG5,?_⟩
  intro j hj
  obtain ⟨i,hi,hgi⟩:=hActive j
  have hSet:active.filter (fun k=>g k=j)={i}:=by
    ext k
    constructor
    · intro hk
      have hk':k∈G:=Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.symm ▸ hj⟩
      have hi':i∈G:=Finset.mem_filter.mpr ⟨hi,hgi.symm ▸ hj⟩
      exact Finset.mem_singleton.mpr (hInj hk' hi' ((Finset.mem_filter.mp hk).2.trans hgi.symm))
    · intro hk
      rw [Finset.mem_singleton.mp hk]
      exact Finset.mem_filter.mpr ⟨hi,hgi⟩
  rw [hSet,Finset.card_singleton]

set_option pp.fullNames true
#print axioms high_passive_count_exact
end M3Integration
