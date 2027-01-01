import NormalizeDyadBank
import ProjectiveGroupZeroFree
import FiniteConductorFromZero

/-! Connecting finite rank-one projective locus to actual dyad groups and
zero-station conductor. The finite-locus hypothesis remains explicit. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype I] [DecidableEq I]

theorem finite_rankone_locus_group_bound
    (a b:I→Fin 3→K)
    (hz:∀ x y:Fin 3→K,x≠0→y≠0→evalBank a x*evalBank b y≠0)
    (he:Module.finrank K (Submodule.span K
      (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))=5)
    (hfinite:(rankOneLines (Submodule.span K
      (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))).Finite) :
    (projectiveGroups (fun i=>Matrix.vecMulVec (a i) (b i))).card≤6 := by
  classical
  let w:=fun i=>Matrix.vecMulVec (a i) (b i)
  let aa:=fun j:ProjectiveGroup w=>a (groupRepresentative w j)
  let bb:=fun j:ProjectiveGroup w=>b (groupRepresentative w j)
  have heq : Submodule.span K (Set.range fun j=>Matrix.vecMulVec (aa j) (bb j))=
      Submodule.span K (Set.range w) := (dyadGroup_span w).symm
  have ha (j:ProjectiveGroup w):aa j≠0 := by
    intro h
    have hnon:Matrix.vecMulVec (aa j) (bb j)≠0:=(groupRepresentative_spec w j).1
    exact hnon (by simp [h])
  have hb (j:ProjectiveGroup w):bb j≠0 := by
    intro h
    have hnon:Matrix.vecMulVec (aa j) (bb j)≠0:=(groupRepresentative_spec w j).1
    exact hnon (by simp [h])
  have hi (j k:ProjectiveGroup w) (hjk:j≠k):
      Matrix.vecMulVec (aa k) (bb k)∉K∙Matrix.vecMulVec (aa j) (bb j) :=
    dyadGroup_distinct w j k hjk
  have hg:=normalized_finite_bound_of_zeroFree aa bb ha hb hi
    (projectiveGroup_zeroFree a b hz)
    (by rw [heq];exact he) (by rw [heq];exact hfinite)
  change (projectiveGroups w).card≤6
  rw [←Fintype.card_coe]
  exact hg

variable {Q S:Type*} [Fintype Q] [Fintype S] [Nonempty Q]

theorem no_zero_station_finite_rankone_locus
    {T:MatrixTape K (Fin 3) Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (eta:Q→K) (heta:eta≠0) (u0:Fin 3→K)
    (hn:∀ i,T.maskLin eta u0 i=1)
    (hgen:MMRank.MatrixDirectionGeneric T.U eta)
    (hne:∀ i,(T.U i).mulVec eta≠0)
    (hM:Module.finrank K (T.maskSpace eta)=3)
    (hd:Module.finrank K (T.conductorD eta)=3)
    (he:Module.finrank K (T.conductorE eta)=5)
    (hpt:WordPointCap T eta) (hmeet:PlaneWordMeetsAtom T eta)
    (hnone:∀ G:Finset I,¬ CAtom T G)
    (hfinite:(rankOneLines (Submodule.span K (Set.range fun i=>
      Matrix.vecMulVec ((T.U i).mulVec eta) (conductorCoordinates T eta hd i)))).Finite) : False := by
  classical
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
  have hp0 (x y:Fin 3→K) (hx:x≠0) (hy:y≠0):evalBank a x*evalBank b y≠0 := by
    apply hz
    · rw [←hrA];exact ⟨x,rfl⟩
    · rw [←hrB];exact ⟨y,rfl⟩
    · intro h;apply hx;apply hiA;simpa using h
    · intro h;apply hy;apply hiB;simpa using h
  have hgroups:=finite_rankone_locus_group_bound a b hp0 hspan hfinite
  exact no_zero_station_finite_conductor hm (by decide) hq hpoint eta heta u0 hn hgen hne hM hd he hpt hmeet hnone hgroups

#print axioms finite_rankone_locus_group_bound
#print axioms no_zero_station_finite_rankone_locus
end M3Integration
