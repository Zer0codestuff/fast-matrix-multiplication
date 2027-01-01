import OddExteriorAWord

/-! Native physical rank-one selector at every rowbank-zero exterior
coordinate. For the singleton-Z frame it combines with literal W
independence and Sylvester to produce a new actual old-A support. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

theorem Z_physical_selector666 {T:Tape} {r:V} {I₀:Finset (Fin 21)}
    (D:StationaryEightData T r (Finset.univ\I₀)) (h:T.BrentExact) (hr:r≠0)
    (hplane:∀i∈I₀,wRow T r i=0) (z:Fin 21) (hz:z∈D.Z):
    ∃q:V,q≠0∧wRow T r z≠0∧T.alpha (Matrix.vecMulVec q (wRow T r z)) z=1∧
      ∀i∈Finset.univ\I₀,i≠z→T.alpha (Matrix.vecMulVec q (wRow T r z)) i=0:=by
  classical
  let J:=Finset.univ\I₀
  let j:{i // i∈J}:=⟨z,D.Zsub hz⟩
  have hzero:∀i∉J,wRow T r i=0:=fun i hi=>hplane i (by simpa [J] using hi)
  have hRzero:∀v∈exteriorRelations T J,v j=0:=fun v hv=>
    relations_zero_on_station T r J D.Z (fun i hi=>((D.Zexact i).mp hi).2) D.u D.weightEq v hv j hz
  obtain ⟨s0,hs0⟩:=M3Pointcap.exists_nonzero_coord hr
  obtain ⟨q,hq,hw,hα,hrest⟩:=exterior_physical_selector h r s0 hs0 J hzero j hRzero
  exact ⟨q,hq,hw,hα,fun i hi hne=>hrest ⟨i,hi⟩ (fun he=>hne (congrArg Subtype.val he))⟩

set_option maxHeartbeats 600000 in
theorem actualA_from_independent_W666 {T:Tape} (h:T.BrentExact)
    (q p:V) (hq:q≠0) (hp:p≠0)
    (G:Finset (Fin 21)) (hG:activeSlice T.rotate (Matrix.vecMulVec q p)=G)
    (hLI:LinearIndependent K (fun i:{j // j∈G}=>T.W i.val)):
    CAtom T.rotate G:=by
  classical
  have hW:Module.finrank K (activeV T.rotate G)=G.card:=by
    change Module.finrank K (Submodule.span K (Set.range fun i:{j // j∈G}=>T.W i.val))=_
    rw [finrank_span_eq_card hLI,Fintype.card_coe]
  have hSyl:=native_slice_sylvester h.rotate (Matrix.vecMulVec q p)
  dsimp only at hSyl
  rw [hG,hW,outer_range_eq_point q p hp,finrank_span_singleton hq,Fintype.card_fin,mul_one] at hSyl
  have hV:Module.finrank K (activeU T.rotate G)≤3:=by omega
  have hpoint:=pointBank_le_activeU h.rotate q p hp
  rw [hG] at hpoint
  have hpt:activeU T.rotate G=pointBank q:=by
    apply (Submodule.eq_of_le_of_finrank_le hpoint _).symm
    rwa [pointBank_finrank q hq,Fintype.card_fin]
  have hup:=exact_point_capacity3 h.rotate (by simp) q hq G (fun i hi=>hpt ▸ activeU_mem T.rotate G i hi)
  have hlo:=rankOne_support_mass h.rotate q p hq hp
  rw [hG,Fintype.card_fin] at hlo
  exact ⟨le_antisymm hup hlo,q,p,hq,hp,hG⟩

#print axioms Z_physical_selector666
#print axioms actualA_from_independent_W666
end M3Odd222
