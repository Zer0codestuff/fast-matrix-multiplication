import H4RationalChain
import MovingHankelPhysicalNormal

/-! Native projected response converts the algebraic pure-short
kernel guard into an unconditional result for exact tapes. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I:Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I]

theorem native_short_hankel_pure
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (C:Fin 5→MatThree F) (hCI:LinearIndependent F C) (hCm:∀j,C j∈T.physicalE eta)
    (G:MatThree F) (hG:G.det≠0) (r:Fin 7→Fin 3→F)
    (hC:∀j,G*C j=movingHankelFiveTests r j)
    (hgen:∀u:Fin 3→F,u≠0→∀B:MatThree F,(∀i,T.maskLin eta u i*T.beta B i=0)→B=0):
    ∀a:Fin 2→F,∀v:Fin 3→F,a≠0→v≠0→shortRuling a v∉ShortKernel r := by
  let E:=Submodule.span F (Set.range C)
  have he:Module.finrank F E=5:=by rw [show E=Submodule.span F (Set.range C) from rfl,finrank_span_eq_card hCI,Fintype.card_fin]
  have hE:E≤T.physicalE eta:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hCm j)
  let H:=(movingHankel5 r).mulVecLin.ker
  let N:=H.map (longPhysicalLin G)
  have hN:∀X∈N,∀D∈E,tracePairLin D X=0:=by
    rintro X ⟨x,hx,rfl⟩ D hD
    exact longPhysical_normal_mem G r C hC x hx D hD
  let d:=Module.finrank F N
  let B:=Module.finBasisOfFinrankEq F N (rfl:Module.finrank F N=d)
  obtain ⟨probe,hProbeI,hProbe⟩:=independent_annihilating_probes eta heta
  obtain ⟨b,hb,hdet⟩:=moving_response_frame_exists T h hi eta heta E hE he N hN B probe hProbe hProbeI hgen
  let Q:H→ₗ[F]N:=((longPhysicalLin G).domRestrict H).codRestrict N
    (fun x=>⟨x.val,x.property,rfl⟩)
  let D:H→ₗ[F]Matrix (Fin 2) (Fin 2) F:=(normalPairFrame N B b).comp Q
  apply short_hankel_no_ruling r D
  intro u v hu hv hmem
  let x:H:=⟨movingRulingVector u v,hmem⟩
  have hu':G.transpose.mulVec u≠0:=by
    intro hz
    have hinj:=Matrix.mulVec_injective_of_det_ne_zero (show G.transpose.det≠0 by rw [Matrix.det_transpose];exact hG)
    exact hu (hinj (hz.trans (Matrix.mulVec_zero G.transpose).symm))
  have hx:(Q x).val=Matrix.vecMulVec v (G.transpose.mulVec u):=longPhysicalLin_ruling G u v
  exact hdet (Q x) (G.transpose.mulVec u) v hu' hv hx

set_option pp.fullNames true
#print axioms native_short_hankel_pure
end M3Integration
