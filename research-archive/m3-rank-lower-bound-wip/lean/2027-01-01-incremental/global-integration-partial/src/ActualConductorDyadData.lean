import FiniteConductorFromZero

/-! Actual normalized critical zero-station conductor coordinate
dyads have span five and a zero-free coordinate product. The
word-level no-overlap premise remains explicit as in F's reduction. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I] [Nonempty Q]

theorem actual_zeroStation_dyad_data {T:MatrixTape K (Fin 3) Q S I}
    (hm:T.IsMinimal) (hq:Fintype.card Q=3)
    (eta:Q→K) (heta:eta≠0) (u0:Fin 3→K)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hpt:WordPointCap T eta) (hmeet:PlaneWordMeetsAtom T eta)
    (hnone:∀ G:Finset I,¬ CAtom T G) :
    let a:=fun i=>(T.U i).mulVec eta
    let b:=conductorCoordinates T eta hd
    (∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0) ∧
      Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))=5 := by
  classical
  dsimp only
  let a:=fun i=>(T.U i).mulVec eta
  let b:=conductorCoordinates T eta hd
  have hcode:dyadCode a b=T.conductorE eta:=actual_conductor_dyadCode_eq T eta hd
  have hspan:Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))=5 := by
    rw [←dyadCode_rank_eq_span,hcode,he]
  have hrA:(evalBank a).range=T.maskSpace eta:=by rw [evalBank_mask_eq];rfl
  have hrB:(evalBank b).range=T.conductorD eta:=evalBank_conductorCoordinates_range T eta hd
  have hiA:Function.Injective (evalBank a) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh:=LinearMap.finrank_range_add_finrank_ker (evalBank a)
    rw [hrA,hM,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hiB:Function.Injective (evalBank b) := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh:=LinearMap.finrank_range_add_finrank_ker (evalBank b)
    rw [hrB,hd,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hz:=zero_station_conductor_nozero hm.1 (by decide) hq eta heta u0 hn hpt hmeet hnone
  refine ⟨?_ ,hspan⟩
  intro x y hx hy
  apply hz
  · rw [←hrA];exact ⟨x,rfl⟩
  · rw [←hrB];exact ⟨y,rfl⟩
  · intro h;apply hx;apply hiA;simpa using h
  · intro h;apply hy;apply hiB;simpa using h

#print axioms actual_zeroStation_dyad_data
end M3Integration
