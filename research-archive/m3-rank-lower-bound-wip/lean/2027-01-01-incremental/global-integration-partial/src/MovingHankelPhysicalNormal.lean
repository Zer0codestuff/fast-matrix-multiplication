import MovingHankelRank
import MovingResponseFrame
import TangentPhysicalGauge

/-! Transform vectorized Hankel normal equations into literal physical
native normals. The source gauge is invertible; rank-one ruling
vectors remain rank-one. The response frame then gives the full
three-row aggregate over any algebraically closed extension. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

def longPhysicalLin (G:MatThree F) : (Fin 3×Fin 3→F)→ₗ[F]MatThree F where
  toFun x:=(Matrix.of fun s p=>x (p,s))*G
  map_add' x y:=by
    have hh:(Matrix.of fun s p=>(x+y) (p,s):MatThree F)=
      (Matrix.of fun s p=>x (p,s))+(Matrix.of fun s p=>y (p,s)):=by ext s p;rfl
    rw [hh,Matrix.add_mul]
  map_smul' c x:=by
    have hh:(Matrix.of fun s p=>(c • x) (p,s):MatThree F)=c • (Matrix.of fun s p=>x (p,s)):=by ext s p;rfl
    rw [hh,Matrix.smul_mul]
    rfl

theorem longPhysicalLin_ruling (G:MatThree F) (u v:Fin 3→F):
    longPhysicalLin G (movingRulingVector u v)=Matrix.vecMulVec v (G.transpose.mulVec u) := by
  change (Matrix.of fun s p=>u p*v s)*G=_
  have h:(Matrix.of fun s p=>u p*v s:MatThree F)=Matrix.vecMulVec v u:=by
    ext s p
    simp [Matrix.vecMulVec_apply,mul_comm]
  rw [h,Matrix.vecMulVec_mul]
  rw [Matrix.mulVec_transpose]

theorem longPhysical_normal_mem (G:MatThree F) (r:Fin 7→Fin 3→F)
    (C:Fin 5→MatThree F) (hC:∀ j,G*C j=movingHankelFiveTests r j)
    (x:Fin 3×Fin 3→F) (hx:x∈(movingHankel5 r).mulVecLin.ker):
    ∀ D∈Submodule.span F (Set.range C),tracePairLin D (longPhysicalLin G x)=0 := by
  let X:MatThree F:=Matrix.of fun p s=>x (p,s)
  have he:longPhysicalLin G x=tangentNormalToPhysical G X:=rfl
  intro D hD
  rw [he,tangent_normal_pairing]
  let g:MatThree F→ₗ[F]F:=(frobToDual X).comp (leftMatrixLin G)
  have hle:Submodule.span F (Set.range C)≤g.ker:=by
    apply Submodule.span_le.mpr
    rintro D ⟨j,rfl⟩
    apply LinearMap.mem_ker.mpr
    change frobToDual X (G*C j)=0
    rw [hC,frobToDual_apply_all]
    have hh:=congrFun (LinearMap.mem_ker.mp hx) j
    simpa [movingHankel5,movingHankelFiveTests,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,X,mul_comm] using hh
  exact LinearMap.mem_ker.mp (hle hD)

theorem independent_annihilating_probes (eta:Fin 3→F) (heta:eta≠0):
    ∃ p:Fin 2→Fin 3→F,LinearIndependent F p∧∀ j,dotProduct (p j) eta=0 := by
  let H:=laneAnnihilator (F∙eta)
  have hdim:Module.finrank F H=2:=by
    have h:=laneAnnihilator_finrank (F∙eta)
    rw [finrank_span_singleton heta,Fintype.card_fin] at h
    change Module.finrank F H+1=3 at h
    omega
  let b:=Module.finBasisOfFinrankEq F H hdim
  refine ⟨fun j=>(b j).val,b.linearIndependent.map' H.subtype (LinearMap.ker_eq_bot.mpr H.subtype_injective),?_⟩
  intro j
  exact (Submodule.mem_dualAnnihilator (dotLin (b j).val)).mp (b j).property eta
    (Submodule.mem_span_singleton_self eta)

theorem native_hankel_full_row_aggregate [IsAlgClosed F]
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (C:Fin 5→MatThree F) (hCI:LinearIndependent F C) (hCm:∀ j,C j∈T.physicalE eta)
    (G:MatThree F) (hG:G.det≠0) (r:Fin 7→Fin 3→F)
    (hC:∀ j,G*C j=movingHankelFiveTests r j)
    (hgen:∀ u:Fin 3→F,u≠0→∀ B:MatThree F,(∀ i,T.maskLin eta u i*T.beta B i=0)→B=0):
    ∀ v:Fin 3→F,(∀ j:Fin 7,dotProduct (r j) v=0)→v=0 := by
  let E:=Submodule.span F (Set.range C)
  have he:Module.finrank F E=5:=by rw [show E=Submodule.span F (Set.range C) from rfl,finrank_span_eq_card hCI,Fintype.card_fin]
  have hE:E≤T.physicalE eta:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hCm j)
  let H:=(movingHankel5 r).mulVecLin.ker
  let N:=H.map (longPhysicalLin G)
  have hN:∀ X∈N,∀ D∈E,tracePairLin D X=0:=by
    rintro X ⟨x,hx,rfl⟩ D hD
    exact longPhysical_normal_mem G r C hC x hx D hD
  let d:=Module.finrank F N
  let B:=Module.finBasisOfFinrankEq F N (rfl:Module.finrank F N=d)
  obtain ⟨probe,hProbeI,hProbe⟩:=independent_annihilating_probes eta heta
  obtain ⟨b,hb,hdet⟩:=moving_response_frame_exists T h hi eta heta E hE he N hN B probe hProbe hProbeI hgen
  let Q:H→ₗ[F]N:=((longPhysicalLin G).domRestrict H).codRestrict N
    (fun x=>⟨x.val,x.property,rfl⟩)
  let D: H→ₗ[F]Matrix (Fin 2) (Fin 2) F:=(normalPairFrame N B b).comp Q
  apply moving_hankel_full_row_aggregate r D
  intro u v hu hv hmem
  let x:H:=⟨movingRulingVector u v,hmem⟩
  have hu':G.transpose.mulVec u≠0:=by
    intro hz
    have hi:=Matrix.mulVec_injective_of_det_ne_zero (show G.transpose.det≠0 by rw [Matrix.det_transpose];exact hG)
    apply hu
    apply hi
    simpa using hz
  have hx:(Q x).val=Matrix.vecMulVec v (G.transpose.mulVec u):=longPhysicalLin_ruling G u v
  exact hdet (Q x) (G.transpose.mulVec u) v hu' hv hx

set_option pp.fullNames true
#print axioms longPhysicalLin_ruling
#print axioms longPhysical_normal_mem
#print axioms independent_annihilating_probes
#print axioms native_hankel_full_row_aggregate
end M3Integration
