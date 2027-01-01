import AffineAllLowLiteral
import ConductorNormalDet
import NativeConicN16
import FirstConductorIntegration

/-! Native t0,d3,e5 all-low active-count16 terminal. All chart data,
normal guard, physical test support and literal rankone factors are
derived from the conductor. The generic hmeet connector remains
explicit until the common first-conductor theorem is imported. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem no_zeroStation_allLow_count16
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hT:T.BrentExact) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta) (hne:∀ i,(T.U i).mulVec eta≠0)
    (hgenZero:∀ v:Fin 3→K,v≠0→∀ B:MatThree K,
      (∀ i,T.maskLin eta v i*T.beta B i=0)→B=0)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hpt:WordPointCap T eta) (hmeet:PlaneWordMeetsAtom T eta)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hLow:∀ i,conductorCoordinates T eta hd i≠0→∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p)
    (hcount:(Finset.univ.filter (fun i=>conductorCoordinates T eta hd i≠0)).card=16) : False := by
  let hm:=exact_length21_minimal hT (by decide) (by decide) (by decide) hi.le
  have hpoint:=strong_pointCapacity hT (by decide) (by decide) (by decide) hi.le
  let a:I→Fin 3→K:=fun i=>(T.U i).mulVec eta
  let d:=conductorCoordinates T eta hd
  let n:Nat:=(projectiveGroups (fun i=>Matrix.vecMulVec (a i) (d i))).card
  have hn8:8≤n:=allLow_zeroStation_group_ge_eight hm (by decide) hpoint eta heta u0 hn hgen hne hM hd he hpt hmeet hnone hLow
  obtain ⟨hz,hspan⟩:=actual_zeroStation_dyad_data hm (by decide) eta heta u0 hn hM hd he hpt hmeet hnone
  obtain ⟨A,B,t,g,w,ht,hact,hdyad⟩:=affine_group_data_of_many a d hz hspan (by omega:7≤n)
  obtain ⟨hactive,b,hU⟩:=affine_allLow_literal_coefficients T eta d hne hLow g w t A B hdyad
  obtain ⟨hE5,hE,C,hCm,hC⟩:=affine_conductor_native_words T hT eta hd he g w t A B hdyad
  have heq:activeConicSupport w=Finset.univ.filter (fun i=>d i≠0) := by
    ext i
    simp [activeConicSupport,hactive]
  have hs:(activeConicSupport w).card=16 := by rw [heq];exact hcount
  have hCI:=conic_native_coefficients_independent T g w t ht (by omega) hact C hC
  obtain ⟨F,hF⟩:=critical_conductor_normalDetGuard T hT eta heta hi.le he hgenZero
  exact native_fixed_allLow_conic16_impossible T hT hi hnone (T.physicalE eta) hE5 F hF
    g w t b A hU ht hn8 hact hs hE C hC hCm hCI

theorem actual_no_zeroStation_allLow_count16
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (eta u0:Fin 3→K) (heta:eta≠0) (hn:∀ i,T.maskLin eta u0 i=1)
    (hdir:MMRank.MatrixDirectionGeneric T.U eta) (hcol:MMRank.MatrixColumnGeneric T.U eta)
    (hray:SplitSupportRayGeneric T eta)
    (hgenZero:∀ v:Fin 3→K,v≠0→∀ B:MatThree K,
      (∀ i,T.maskLin eta v i*T.beta B i=0)→B=0)
    (hd:Module.finrank K (T.conductorD eta)=3) (he:Module.finrank K (T.conductorE eta)=5)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hLow:∀ i,conductorCoordinates T eta hd i≠0→∃ p:Fin 3→K,p≠0 ∧ T.U i∈pointBank p)
    (hcount:(Finset.univ.filter (fun i=>conductorCoordinates T eta hd i≠0)).card=16) : False := by
  obtain ⟨hne,hM,hpt,hmeet⟩:=actual_zeroStation_base_guards hm hi eta u0 heta hn hdir hcol hray
  exact no_zeroStation_allLow_count16 T hm.1 hi eta u0 heta hn hdir hne hgenZero hM hd he hpt hmeet hnone hLow hcount

set_option pp.fullNames true
#print axioms no_zeroStation_allLow_count16
#print axioms actual_no_zeroStation_allLow_count16
end M3Integration
