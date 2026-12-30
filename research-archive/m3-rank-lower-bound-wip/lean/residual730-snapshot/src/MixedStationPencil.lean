import StationPencilAggregates
import PencilEndpointOther
import OutsideFourBoth
import ExactPlaneEight
/-! An actual station in a supported two-test family of size at most seven.
When no other actual atom is contained in the support, the second pencil
endpoint has exactly four outside labels and a single mixed old one. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem mixed_station_pencil730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (hG:G.card≤7)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h2:Module.finrank K E=2)
    (a0 r0:Fin 3→K) (ha0:a0≠0) (hr0:r0≠0)
    (hC0:Matrix.vecMulVec a0 r0∈E)
    (h3:(activeSlice T (Matrix.vecMulVec a0 r0)).card=3)
    (hOnly:∀ H⊆G,CAtom T H→H=activeSlice T (Matrix.vecMulVec a0 r0)) :
    let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
    ∃ a1 r1:Fin 3→K,∃ l:I,
      a1≠0∧r1≠0∧K∙a1≠K∙a0∧K∙r1≠K∙r0∧Matrix.vecMulVec a1 r1∈E∧
      (activeSlice T (Matrix.vecMulVec a1 r1))∩G0={l} ∧
      (activeSlice T (Matrix.vecMulVec a1 r1))\G0=G\G0 ∧
      (G\G0).card=4 ∧
      activeU T (G\G0)=pointBank a1⊔K∙T.U l ∧
      activeU T.reverse.rotate (G\G0)=pointBank r1⊔K∙(T.V l).transpose ∧
      LinearIndependent K (fun i:{j // j∈G\G0}=>T.U i.val) ∧
      LinearIndependent K (fun i:{j // j∈G\G0}=>(T.V i.val).transpose) := by
  classical
  let G0:=activeSlice T (Matrix.vecMulVec a0 r0)
  obtain ⟨hc,hr⟩:=station_pencil_aggregate_two730 h hI G hG E hE h2 a0 r0 ha0 hr0 hC0 h3
  obtain ⟨a,b,r,s,ha,hb,hr',hs,hab,hrs,hspan⟩:=
    supported_pencil_splits730 h G hG (by simp) E hE h2 hc hr
  obtain ⟨a1,r1,ha1,hr1,hac,hrc,hC1⟩:=
    split_other_endpoint730 E a0 a b r0 r s ha0 hr0 ha hb hr' hs hab hrs hspan hC0
  let G1:=activeSlice T (Matrix.vecMulVec a1 r1)
  have hG0:G0⊆G:=by
    intro i hi
    by_contra hn
    exact (show T.gamma (Matrix.vecMulVec a0 r0) i≠0 by simpa [G0,activeSlice] using hi)
      (hE _ hC0 i hn)
  have hG1:G1⊆G:=by
    intro i hi
    by_contra hn
    exact (show T.gamma (Matrix.vecMulVec a1 r1) i≠0 by simpa [G1,activeSlice] using hi)
      (hE _ hC1 i hn)
  have hno3:G1.card≠3:=by
    intro hh
    have hAtom:CAtom T G1:=⟨hh,a1,r1,ha1,hr1,rfl⟩
    have he:=hOnly G1 hG1 hAtom
    have hU1:=rankOne_support3_bank h a1 r1 ha1 hr1 (by simp) hh
    have hU0:=rankOne_support3_bank h a0 r0 ha0 hr0 (by simp) h3
    change activeU T G1=pointBank a1 at hU1
    change activeU T G0=pointBank a0 at hU0
    rw [he,hU0] at hU1
    have hdis:=pointBank_disjoint_of_distinct (Q:=Fin 3) a1 a0 ha1 ha0 hac
    rw [←hU1] at hdis
    have hz:pointBank (Q:=Fin 3) a0=⊥:=by simpa using hdis.eq_bot
    have hd:=pointBank_finrank (Q:=Fin 3) a0 ha0
    rw [hz,finrank_bot,Fintype.card_fin] at hd
    omega
  have hno4:G1.card≠4:=exact_noSupportFour h hI a1 r1 ha1 hr1
  have hmass:=rankOne_support_mass h a1 r1 ha1 hr1
  rw [Fintype.card_fin] at hmass
  change 3≤G1.card at hmass
  have h5:5≤G1.card:=by omega
  have hOsub:G1\G0⊆G\G0:=by intro i hi;exact Finset.mem_sdiff.mpr ⟨hG1 (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩
  have hcapG:(G\G0).card≤4:=by
    rw [Finset.card_sdiff_of_subset hG0]
    have hg0:G0.card=3:=h3
    omega
  have hcap: (G1\G0).card≤4:=(Finset.card_le_card hOsub).trans hcapG
  obtain ⟨l,hl,h4,hspanU,hspanV,hli,hliv⟩:=outside_four_both h a0 a1 r0 r1 ha0 ha1 hr0 hr1 hac hrc
    (by simp) h3 h5 hcap
  change (G1\G0).card=4 at h4
  have he:G1\G0=G\G0:=Finset.eq_of_subset_of_card_le hOsub (by omega)
  have h4':(G\G0).card=4:=he ▸ h4
  let F : Finset I→Prop:=fun H=>activeU T H=pointBank a1⊔K∙T.U l ∧
      activeU T.reverse.rotate H=pointBank r1⊔K∙(T.V l).transpose ∧
      LinearIndependent K (fun i:{j // j∈H}=>T.U i.val) ∧
      LinearIndependent K (fun i:{j // j∈H}=>(T.V i.val).transpose)
  have hF:F (G1\G0):=⟨hspanU,hspanV,hli,hliv⟩
  have hF':F (G\G0):=he ▸ hF
  exact ⟨a1,r1,l,ha1,hr1,hac,hrc,hC1,hl,he,h4',hF'.1,hF'.2.1,hF'.2.2.1,hF'.2.2.2⟩

#print axioms mixed_station_pencil730
end M3Low223
