import NativeConicN15
import NativeConicN16
import N17TerminalPack
import ZeroStationFixedN15
import AllLowActiveCount

/-! Complete fixed all-low zero-station d3/e5 branch, using the
actual normalized generic first-conductor chart and exact native
support count. It does not assert that every active term is low. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem actual_no_zeroStation_fixed_allLow
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta)
    (hgenZero:∀ v:Fin 3→K,v≠0→∀ B:MatThree K,
      (∀ i,T.maskLin eta v i*T.beta B i=0)→B=0)
    (hd:Module.finrank K (T.conductorD eta)=3) (he:Module.finrank K (T.conductorE eta)=5)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hLow:∀ i,conductorCoordinates T eta hd i≠0→∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p) : False := by
  obtain ⟨hne,hM,hpt,hmeet⟩:=actual_zeroStation_base_guards hm hi eta u0 heta hn hdir hcol hray
  let T0:=T
  let a:I→Fin 3→K:=fun i=>(T.U i).mulVec eta
  let d:=conductorCoordinates T eta hd
  let n:Nat:=(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (d i))).card
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hpoint:=strong_pointCapacity hm.1 (by decide) (by decide) (by decide) hi.le
  have hn8:8≤n:=allLow_zeroStation_group_ge_eight hmin (by decide) hpoint eta heta u0 hn hdir hne hM hd he hpt hmeet hnone hLow
  obtain ⟨hz,hspan⟩:=actual_zeroStation_dyad_data hmin (by decide) eta heta u0 hn hM hd he hpt hmeet hnone
  obtain ⟨A,B,t,g,w,ht,hact,hdyad⟩:=affine_group_data_of_many a d hz hspan (by omega:7≤n)
  obtain ⟨hactive,b,hU⟩:=affine_allLow_literal_coefficients T eta d hne hLow g w t A B hdyad
  obtain ⟨hE5,hE,C,hCm,hC⟩:=affine_conductor_native_words T hm.1 eta hd he g w t A B hdyad
  have hCI:=conic_native_coefficients_independent T g w t ht (by omega) hact C hC
  let G:=activeConicSupport w
  have hU':∀ i∈G,T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i):=fun i hi=>hU i (Finset.mem_filter.mp hi).2
  obtain ⟨hGlo,hGhi⟩:=exact_allLow_active_count_bounds T hm.1 hi (T.physicalE eta) hE5 G hE _ b hU'
  obtain ⟨F,hF⟩:=critical_conductor_normalDetGuard T hm.1 eta heta hi.le he hgenZero
  by_cases h15:G.card=15
  · exact fixed_allLow_conic_n15_length21 T hm.1 hi.le hnone (T.physicalE eta) hE5 F hF
      g w t b A hU C hC ht (by omega) hact h15 hE
  · by_cases h16:G.card=16
    · exact native_fixed_allLow_conic16_impossible T hm.1 hi hnone (T.physicalE eta) hE5 F hF
        g w t b A hU ht hn8 hact h16 hE C hC hCm hCI
    · have h17:G.card=17:=by omega
      exact native_fixed_allLow_conic17_impossible T hm.1 hi (T.physicalE eta) hE5 G h17 hE
        (fun i=>A (affineQuad (t (g i)))) b g w t hU' C hC hCm hCI

set_option pp.fullNames true
#print axioms actual_no_zeroStation_fixed_allLow
end M3Integration
