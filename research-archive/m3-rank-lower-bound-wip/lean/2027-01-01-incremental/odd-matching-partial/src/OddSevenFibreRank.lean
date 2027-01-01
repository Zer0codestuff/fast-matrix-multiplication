import OddMixedExtras
import OddStationaryEight
import WeakPointCap

/-! Codimension-one diagonal code and relation space: every supported
fibre has a direct literal dual budget. The relation space need not
be stationary for this lower bound. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem map_codim_one_le666 {X Y:Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]
    (S R:Submodule K X) (hSR:S≤R) (hd:Module.finrank K R=Module.finrank K S+1)
    (f:X→ₗ[K] Y):Module.finrank K (R.map f)≤Module.finrank K (S.map f)+1:=by
  classical
  have hlt:S<R:=lt_of_le_of_ne hSR (by
    intro he
    rw [he] at hd
    omega)
  obtain ⟨v,hv,hvnot⟩:=exists_mem_notMem_of_lt hlt
  have hspan:S⊔K∙v≤R:=sup_le hSR ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
  have hlt':S<S⊔K∙v:=lt_of_le_of_ne le_sup_left (fun he=>hvnot (he.symm ▸ (show v∈S⊔K∙v from (show K∙v≤S⊔K∙v from le_sup_right) (Submodule.mem_span_singleton_self v))))
  have hdim:=Submodule.finrank_lt_finrank_of_lt hlt'
  have he:R=S⊔K∙v:=(Submodule.eq_of_le_of_finrank_le hspan (by omega)).symm
  rw [he,Submodule.map_sup]
  have hs:=Submodule.finrank_sup_add_finrank_inf_eq (S.map f) ((K∙v).map f)
  have hl:=Submodule.finrank_map_le f (K∙v:Submodule K X)
  have hv0:v≠0:=fun he=>hvnot (he.symm ▸ Submodule.zero_mem S)
  rw [finrank_span_singleton hv0] at hl
  omega

theorem fibre_fixed666 {L:Type*} [Fintype L] (t:L→K) (l:K) (z:L→K)
    (hz:z∈fibreSupported t l):fibreLin t l z=z:=by
  funext i
  by_cases hi:t i=l
  · simp [fibreLin,fibrePart,hi]
  · have hh:=hz i hi
    simp [fibreLin,fibrePart,hi,hh]

set_option maxHeartbeats 800000 in
theorem alphaSection_projected_relation_rank_bound666 {T:Tape} (h:T.BrentExact)
    (r:V) (hr:r≠0) (J:Finset (Fin 21)) (hzero:∀i∉J,wRow T r i=0)
    (τ:{i // i∈J}→K) (l:K):
    (groupLabels J τ l).card≤Module.finrank K (alphaSection T J τ l)+
      Module.finrank K ((exteriorRelations T J).map (fibreLin τ l)):=by
  classical
  let R:=exteriorRelations T J
  let F:=fibreSupported τ l
  let Rp:=R.map (fibreLin τ l)
  let A:=alphaSection T J τ l
  let Q:=laneAnnihilator Rp⊓F
  let f:=exteriorAlpha T J
  have he:A.map f=Q:=by
    ext z
    constructor
    · rintro ⟨C,hC,rfl⟩
      refine ⟨?_,hC⟩
      apply (Submodule.mem_dualAnnihilator _).mpr
      rintro _ ⟨v,hv,rfl⟩
      change dotProduct (f C) (fibreLin τ l v)=0
      rw [←fibre_dot_swap,fibre_fixed666 τ l (f C) hC]
      exact exteriorAlpha_orthogonal T J C v hv
    · rintro ⟨hAnn,hF⟩
      have horth:∀v∈R,dotProduct z v=0:=by
        intro v hv
        have he:dotProduct z v=dotProduct z (fibreLin τ l v):=by
          rw [←fibre_dot_swap,fibre_fixed666 τ l z hF]
        rw [he]
        exact (Submodule.mem_dualAnnihilator _).mp hAnn _ ⟨v,hv,rfl⟩
      obtain ⟨C,hC⟩:=exterior_dual_lift T J z horth
      have hEq:f C=z:=funext hC
      exact ⟨C,by change f C∈F;rw [hEq];exact hF,hEq⟩
  have hinj:=exteriorAlpha_injective h r hr J hzero
  have hQdim:Module.finrank K A=Module.finrank K Q:=by
    rw [←he]
    exact (Submodule.equivMapOfInjective f hinj A).finrank_eq
  have hAnn:=laneAnnihilator_finrank Rp
  have hsum:=Submodule.finrank_sup_add_finrank_inf_eq (laneAnnihilator Rp) F
  have hsup:=Submodule.finrank_le (laneAnnihilator Rp⊔F)
  rw [Module.finrank_fintype_fun_eq_card] at hsup
  have hFdim:Module.finrank K F=(groupLabels J τ l).card:=by
    rw [show F=fibreSupported τ l from rfl,fibreSupported_finrank,groupLabels_card]
  change Module.finrank K ↥(laneAnnihilator Rp⊔F)+Module.finrank K Q=
    Module.finrank K (laneAnnihilator Rp)+Module.finrank K F at hsum
  rw [hFdim,←hQdim] at hsum
  change (groupLabels J τ l).card≤Module.finrank K A+Module.finrank K Rp
  omega

theorem stationary_fibre_rank_budget666 {T:Tape} (h:T.BrentExact)
    (r:V) (hr:r≠0) (J:Finset (Fin 21)) (hz:∀i∉J,wRow T r i=0)
    (S:Submodule K ({i // i∈J}→K)) (hS:S≤exteriorRelations T J)
    (hcodim:Module.finrank K (exteriorRelations T J)=Module.finrank K S+1)
    (τ:{i // i∈J}→K) (l:K) (hclosed:∀v∈S,fibreLin τ l v∈S):
    (groupLabels J τ l).card≤Module.finrank K (alphaSection T J τ l)+
      Module.finrank K ↥(S⊓fibreSupported τ l)+1:=by
  have h1:=alphaSection_projected_relation_rank_bound666 h r hr J hz τ l
  have h2:=map_codim_one_le666 S (exteriorRelations T J) hS hcodim (fibreLin τ l)
  have he:S.map (fibreLin τ l)=S⊓fibreSupported τ l:=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hclosed v hv,fibrePart_supported τ v l⟩
    · rintro ⟨hSz,hF⟩
      exact ⟨z,hSz,fibre_fixed666 τ l z hF⟩
  rw [he] at h2
  omega

theorem fibre_U_rank_bound666 {T:Tape} (J:Finset (Fin 21))
    (S:Submodule K ({i // i∈J}→K)) (hS:S≤exteriorRelations T J)
    (τ:{i // i∈J}→K) (l:K):
    Module.finrank K (activeU T (groupLabels J τ l))+Module.finrank K ↥(S⊓fibreSupported τ l)
      ≤(groupLabels J τ l).card:=by
  have h:=map_fibre_rank (bankMap (K:=K) (fun i:{i // i∈J}=>T.U i)) τ l
  change Module.finrank K ((fibreSupported τ l).map (bankMap _))+
    Module.finrank K ↥(exteriorRelations T J⊓fibreSupported τ l)=Nat.card {j // τ j=l} at h
  rw [fibre_U_image,←groupLabels_card J τ l] at h
  have hle:=Submodule.finrank_mono (inf_le_inf hS (le_refl (fibreSupported τ l)))
  omega

#print axioms map_codim_one_le666
#print axioms alphaSection_projected_relation_rank_bound666
#print axioms stationary_fibre_rank_budget666
#print axioms fibre_U_rank_bound666
end M3Odd222
