import OddMixedExtras
import OddPlaneSevenData
import FullPointFiveCapacity
import NativeProjectionMinimum
import Foundation
import NativeFiveStrict

/-! Five-label projected rank-one block and three independent
physical W quotient pivots exclude the noninvariant-R growth branch
using actual strict native five rank14 on the full augmented tape. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 1000000 in
theorem five_label_triple_delete666 {T:Tape} (h:T.BrentExact) (r:V) (hr:r≠0)
    (L:Finset (Fin 21)) (h5:L.card=5)
    (h1:Module.finrank K (exteriorBeta T r L).range≤1)
    (e:Fin 3→Fin 21) (he:Function.Injective e) (hout:∀j,e j∉L)
    (hLI:LinearIndependent K (fun j=>wRow T r (e j))):False:=by
  classical
  let N:=rowOnlyBank (K∙r)⊔activeV T L
  have hN:=exterior_beta_rank_rowbank T r hr L
  change Module.finrank K N=Fintype.card (Fin 3)+_ at hN
  rw [Fintype.card_fin] at hN
  have hN4:Module.finrank K N≤4:=by omega
  let E:=N.dualAnnihilator.comap
    (traceLinearMap : M→ₗ[K] Module.Dual K M)
  have hemap:E.map traceLinearMap=N.dualAnnihilator:=
    Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr traceLinearMap_surjective];exact le_top)
  have hedim:=(Submodule.equivMapOfInjective traceLinearMap
    (show Function.Injective (traceLinearMap : M→ₗ[K] Module.Dual K M) from tracePairLin_injective) E).finrank_eq
  rw [hemap] at hedim
  have hdim:=Subspace.finrank_add_finrank_dualAnnihilator_eq N
  simp only [Module.finrank_matrix,Module.finrank_self,mul_one,Fintype.card_fin] at hdim
  have hE5:5≤Module.finrank K E:=by omega
  obtain ⟨v,hv⟩ : ∃ v:Fin 5→E,LinearIndependent K v:=exists_linearIndependent_of_le_finrank hE5
  let E0:=(Submodule.span K (Set.range v)).map E.subtype
  have hE0:Module.finrank K E0=5:=by
    rw [←(Submodule.equivMapOfInjective E.subtype Subtype.val_injective _).finrank_eq,finrank_span_eq_card hv,Fintype.card_fin]
  have hE0E:E0≤E:=by rintro B ⟨x,hx,rfl⟩;exact x.property
  have hplane(B:M) (hB:B∈E0):leftApply r B=0:=by
    apply (leftApply_zero_iff_ann_rowBank r B).mpr
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro V' hV'
    exact (Submodule.mem_dualAnnihilator _).mp (hE0E hB) _ ((show rowOnlyBank (K∙r)≤N from le_sup_left) hV')
  let G:=Finset.univ\L
  have hG:supported T.rotate.rotate G E0:=by
    intro B hB k hk
    have hkL:k∈L:=by simpa [G] using hk
    exact (Submodule.mem_dualAnnihilator _).mp (hE0E hB) _
      ((show activeV T L≤N from le_sup_right) (Submodule.subset_span ⟨⟨k,hkL⟩,rfl⟩))
  let D:Finset (Fin 21):=Finset.univ.image e
  have hD3:D.card=3:=by simp [D,Finset.card_image_of_injective _ he]
  have hDsub:D⊆G:=by
    intro i hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hout j⟩
  let w:Fin 3→M:=fun j=>T.W (e j)
  have hLI':LinearIndependent K (fun a:Fin 3=>leftApply r (w a)):=by
    convert hLI using 1
    funext a
    simp [w,leftApply_eq_vecMul,wRow]
  obtain ⟨F,hF⟩:=M3Foundation.linear_interpolate hLI' w
  obtain ⟨T',hT',hE',_⟩:=graphWDeletion_native_test h r F G D E0 hG hplane (by
    intro i hi
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi
    exact hF j)
  have hG16:G.card=16:=by simp [G,Finset.card_sdiff,h5]
  have hcard:((G\D).map (Function.Embedding.inl : Fin 21↪Sum (Fin 21) (Fin 3×Fin 3))).card=13:=by
    rw [Finset.card_map,Finset.card_sdiff_of_subset hDsub,hD3,hG16]
  have hbad:=native_five14 hT'.rotate.rotate (by simp) _ E0 hE' hE0
  rw [hcard] at hbad
  omega

#print axioms five_label_triple_delete666
end M3Odd222
