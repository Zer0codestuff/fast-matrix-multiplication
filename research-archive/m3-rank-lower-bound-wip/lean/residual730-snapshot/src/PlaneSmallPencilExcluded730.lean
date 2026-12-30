import MixedStationPencil
import ExactPlaneSeven
/-! An exact-six plane with a missed old atom and no other atom supported
there cannot have a two-dimensional exterior-kernel B family. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem plane_small_pencil_excluded730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (r t0 b0:Fin 3→K) (ht0:t0≠0) (hb0:b0≠0)
    (I₀ L:Finset I) (h6:I₀.card≤6)
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t0 b0)=L)
    (hL3:L.card=3) (hLin:L⊆I₀) (hmiss:dotProduct r t0=0)
    (hOnly:∀ H⊆I₀,CAtom T.rotate.rotate H→H=L)
    (hE2:Module.finrank K (planeBFamily T r I₀)=2):False:=by
  classical
  let E:=planeBFamily T r I₀
  have hE:supported T.rotate.rotate I₀ E:=by
    intro B hB i hi
    exact (planeBFamily_membership T r I₀ B).mp hB |>.2 i hi
  have hB0:Matrix.vecMulVec t0 b0∈E:=by
    apply (planeBFamily_membership T r I₀ _).mpr
    constructor
    · rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,hmiss,zero_smul]
    · intro i hi
      have hh:i∉L:=fun hLmem=>hi (hLin hLmem)
      rw [← hL] at hh
      simpa [activeSlice,MatrixTape.beta] using hh
  have hh:=mixed_station_pencil730 h.rotate.rotate hI I₀ (by omega) E hE hE2 t0 b0 ht0 hb0 hB0
    (by rwa [hL]) (by intro H hH hA; rw [hL]; exact hOnly H hH hA)
  dsimp only at hh
  obtain ⟨t,b,l,_,_,_,_,_,_,_,h4,_,_,_,_⟩:=hh
  rw [hL,Finset.card_sdiff_of_subset hLin,hL3] at h4
  omega

#print axioms plane_small_pencil_excluded730
end M3Low223
