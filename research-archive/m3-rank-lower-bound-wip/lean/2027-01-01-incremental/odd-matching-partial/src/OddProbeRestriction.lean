import OddSevenFibreRank
import OddPlaneSevenData
import CriticalFiber

/-! Full-coordinate probe weighting commutes with every label
restriction. Consequently the dimensions of closed supported
fibres are exactly the projected literal beta ranks. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223 M3CriticalFive
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem restrict_probeCode666 (T:Tape) (r a:V) (J G:Finset (Fin 21)) (hG:G⊆J):
    (probeCode T r J a).map (restrictWord J G hG)=probeCode T r G a:=by
  ext z
  constructor
  · rintro ⟨v,⟨w,⟨B,rfl⟩,rfl⟩,rfl⟩
    exact ⟨exteriorBeta T r G B,⟨B,rfl⟩,rfl⟩
  · rintro ⟨v,⟨B,rfl⟩,rfl⟩
    exact ⟨weightMap (fun i:{i // i∈J}=>T.gamma (Matrix.vecMulVec a r) i) (exteriorBeta T r J B),
      ⟨exteriorBeta T r J B,⟨B,rfl⟩,rfl⟩,rfl⟩

theorem probe_fibre_finrank666 (T:Tape) (r a:V) (J:Finset (Fin 21))
    (ha:∀i∈J,T.gamma (Matrix.vecMulVec a r) i≠0)
    (τ:{i // i∈J}→K) (l:K)
    (hclosed:∀v∈probeCode T r J a,fibreLin τ l v∈probeCode T r J a):
    Module.finrank K ↥(probeCode T r J a⊓fibreSupported τ l)=
      Module.finrank K (exteriorBeta T r (groupLabels J τ l)).range:=by
  rw [fibre_restriction_rank J _ τ l hclosed,restrict_probeCode666,
    probeCode_finrank T r (groupLabels J τ l) a (fun i hi=>ha i (groupLabels_subset J τ l hi))]

theorem invariant_fibre_closed666 {X:Type*} [Fintype X] (S:Submodule K (X→K)) (t:X→K)
    (hInv:∀v∈S,t*v∈S) (l:K) (v:X→K) (hv:v∈S):
    fibreLin t l v∈S:=by
  classical
  by_cases hl:l∈M3CriticalFive.fiberValues t
  · have hh:=fiber_projection_stable S t hInv ⟨l,hl⟩ v hv
    have he:MMRank.coordinateProjection K (fiberSet t l) v=fibreLin t l v:=by
      funext i
      by_cases hi:t i=l <;> simp [MMRank.coordinateProjection,fiberSet,fibreLin,fibrePart,hi]
    rwa [he] at hh
  · have he:fibreLin t l v=0:=by
      funext i
      have hi:t i≠l:=by
        intro h
        apply hl
        simpa [M3CriticalFive.fiberValues] using (show ∃j:X,t j=l from ⟨i,h⟩)
      simp [fibreLin,fibrePart,hi]
    rw [he]
    exact Submodule.zero_mem _

namespace OddPlaneSevenData
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:Fin 3→K} {J:Finset (Fin 21)} (D:OddPlaneSevenData T r J)

theorem probe_zero_on_Z666 (z:Fin 21) (hz:z∈D.Z)
    (v:({i // i∈J}→K)) (hv:v∈probeCode T r J D.x):
    v ⟨z,D.Zsub hz⟩=0:=by
  obtain ⟨q,hq⟩:=rowBank_outer r (T.V z) ((D.Zexact z).mp hz).2
  exact probeCode_zero_on_row T r J D.x ⟨z,D.Zsub hz⟩ q hq v hv

theorem R_zero_on_Z_of_growth666
    (hR:exteriorRelations T J=probeCode T r J D.x⊔(probeCode T r J D.x).map
      (M3CriticalFive.diagMul (fun i=>D.v i/D.u i)))
    (z:Fin 21) (hz:z∈D.Z) (v:({i // i∈J}→K)) (hv:v∈exteriorRelations T J):
    v ⟨z,D.Zsub hz⟩=0:=by
  rw [hR] at hv
  obtain ⟨s,hs,t,⟨y,hy,rfl⟩,rfl⟩:=Submodule.mem_sup.mp hv
  change s ⟨z,D.Zsub hz⟩+(D.v ⟨z,D.Zsub hz⟩/D.u ⟨z,D.Zsub hz⟩)*y ⟨z,D.Zsub hz⟩=0
  rw [D.probe_zero_on_Z666 z hz s hs,D.probe_zero_on_Z666 z hz y hy,mul_zero,zero_add]

theorem R_restrict_eq_S666
    (hR:exteriorRelations T J=probeCode T r J D.x⊔(probeCode T r J D.x).map
      (M3CriticalFive.diagMul (fun i=>D.v i/D.u i)))
    (τ:{i // i∈J}→K) (l:K) (t:K)
    (hconst:∀i,τ i=l→D.v i/D.u i=t):
    (exteriorRelations T J).map (restrictWord J (groupLabels J τ l) (groupLabels_subset J τ l))=
      (probeCode T r J D.x).map (restrictWord J (groupLabels J τ l) (groupLabels_subset J τ l)):=by
  classical
  let G:=groupLabels J τ l
  let f:({i // i∈J}→K)→ₗ[K]({i // i∈G}→K):=restrictWord J G (groupLabels_subset J τ l)
  have he(v:{i // i∈J}→K):f (M3CriticalFive.diagMul (fun i=>D.v i/D.u i) v)=t•f v:=by
    funext j
    let i:{i // i∈J}:=⟨j.val,groupLabels_subset J τ l j.property⟩
    have hi:τ i=l:=(groupLabels_mem_iff J τ l i).mp j.property
    change (D.v i/D.u i)*v i=t*v i
    rw [hconst i hi]
  apply le_antisymm
  · rw [hR,Submodule.map_sup]
    apply sup_le le_rfl
    rintro z ⟨y,⟨v,hv,rfl⟩,rfl⟩
    change f (M3CriticalFive.diagMul (fun i=>D.v i/D.u i) v)∈_
    rw [he]
    exact Submodule.smul_mem _ t ⟨v,hv,rfl⟩
  · exact Submodule.map_mono D.S_le_R

end OddPlaneSevenData

#print axioms restrict_probeCode666
#print axioms probe_fibre_finrank666
#print axioms invariant_fibre_closed666
#print axioms OddPlaneSevenData.R_zero_on_Z_of_growth666
#print axioms OddPlaneSevenData.R_restrict_eq_S666
end M3Odd222
