import CriticalResponseEvalRange
/-! Native bilinear row annihilator for a response plane. Surjectivity
of every nonzero pencil evaluation rules out rank-one projected row
pairs, independently of any dimension count. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K Z:Type*} [Field K] [AddCommGroup Z] [Module K Z] [Module.Finite K Z]

theorem planeAnn_mem_responseAnn
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z) (h0:z0≠0) (h1:z1≠0)
    (H:Submodule K (Fin 3→K))
    (he:∀ z:Z,z≠0→R.map (fixedResponseEval z)=H) :
    (laneAnnihilator H).prod (laneAnnihilator H)≤responseAnnSpace R z0 z1:=by
  intro x hx
  apply (responseAnnSpace_spec _ _ _ _).mpr
  intro r hr
  have hz0:r z0∈H:=by rw [←he z0 h0]; exact ⟨r,hr,rfl⟩
  have hz1:r z1∈H:=by rw [←he z1 h1]; exact ⟨r,hr,rfl⟩
  have h0:(dotLin x.1)∈H.dualAnnihilator:=hx.1
  have h1:(dotLin x.2)∈H.dualAnnihilator:=hx.2
  have hh0:dotProduct x.1 (r z0)=0:=(Submodule.mem_dualAnnihilator _).mp h0 _ hz0
  have hh1:dotProduct x.2 (r z1)=0:=(Submodule.mem_dualAnnihilator _).mp h1 _ hz1
  rw [hh0,hh1,add_zero]

theorem planeAnn_quotient_no_rankone
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (z0 z1:Z)
    (hZi:∀ a b:K,(a≠0∨b≠0)→a•z0+b•z1≠0)
    (H C:Submodule K (Fin 3→K)) (hC:C=laneAnnihilator H)
    (he:∀ z:Z,z≠0→R.map (fixedResponseEval z)=H)
    (q:responseAnnSpace R z0 z1)
    (hq:(C.mkQ q.val.1,C.mkQ q.val.2)≠0):
    ¬ (C.mkQ q.val.1=0∨∃ a:K,C.mkQ q.val.2=a•C.mkQ q.val.1):=by
  have hz0:z0≠0:=by simpa using hZi 1 0 (Or.inl one_ne_zero)
  have hz1:z1≠0:=by simpa using hZi 0 1 (Or.inr one_ne_zero)
  have hmem {z:Z} (hz:z≠0) (r:Z→ₗ[K](Fin 3→K)) (hr:r∈R):r z∈H:=by
    rw [←he z hz]
    exact ⟨r,hr,rfl⟩
  have hCspec (s:Fin 3→K):s∈C↔∀ v∈H,dotProduct s v=0:=by
    rw [hC]
    change dotLin s∈H.dualAnnihilator↔_
    exact Submodule.mem_dualAnnihilator _
  have hAnn:=(responseAnnSpace_spec R z0 z1 q.val).mp q.property
  have hbot (h0:q.val.1∈C) (h1:q.val.2∈C):False:=
    hq (Prod.ext ((Submodule.Quotient.mk_eq_zero C).mpr h0) ((Submodule.Quotient.mk_eq_zero C).mpr h1))
  rintro (hx|⟨a,ha⟩)
  · have hqC:q.val.1∈C:=(Submodule.Quotient.mk_eq_zero C).mp hx
    apply hbot hqC
    apply (hCspec _).mpr
    intro v hv
    rw [←he z1 hz1] at hv
    obtain ⟨r,hr,rfl⟩:=hv
    have hh:=hAnn r hr
    rwa [(hCspec _).mp hqC _ (hmem hz0 r hr),zero_add] at hh
  · have hdiff:q.val.2-a•q.val.1∈C:=by
      apply (Submodule.Quotient.mk_eq_zero C).mp
      change C.mkQ (q.val.2-a•q.val.1)=0
      rw [map_sub,map_smul,ha,sub_self]
    let z:=z0+a•z1
    have hz:z≠0:=by simpa [z] using hZi 1 a (Or.inl one_ne_zero)
    have hqC:q.val.1∈C:=by
      apply (hCspec _).mpr
      intro v hv
      rw [←he z hz] at hv
      obtain ⟨r,hr,rfl⟩:=hv
      have hh:=hAnn r hr
      have he0:dotProduct (q.val.2-a•q.val.1) (r z1)=0:=(hCspec _).mp hdiff _ (hmem hz1 r hr)
      change dotProduct q.val.1 (r (z0+a•z1))=0
      rw [map_add,map_smul,dotProduct_add,dotProduct_smul,smul_eq_mul]
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at he0
      linear_combination hh-he0
    have hh:C.mkQ q.val.2=0:=by rw [ha,show C.mkQ q.val.1=0 from (Submodule.Quotient.mk_eq_zero C).mpr hqC,smul_zero]
    exact hbot hqC ((Submodule.Quotient.mk_eq_zero C).mp hh)

#print axioms planeAnn_mem_responseAnn
#print axioms planeAnn_quotient_no_rankone
end M3Foundation
