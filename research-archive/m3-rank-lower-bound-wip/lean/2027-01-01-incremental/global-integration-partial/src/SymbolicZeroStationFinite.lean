import SymbolicZeroStationChart
import GroundDyadGroupTransfer
import GenericFiniteZeroStation

/-! The symbolic finite-group branch is excluded by a single
normalized ground specialization. Projective group count survives
both specialization on the rank-open and exact nonzero normalization;
no maximality claim is made for a non-algebraically-closed field. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms MvPolynomial Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
theorem symbolic_zeroStation_group_ge_seven
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hnone:∀ G:Finset I,¬ CAtom T G)
    (hd:P.d=3) (he:P.e=5) :
    7≤(RationalConic.projectiveGroups (symbolicZeroStationDyad P hd)).card := by
  by_contra! hsmall
  let F:=SourceField K
  let a:Fin 3→I→MvPolynomial (Fin 3) K:=fun p i=>physicalMaskPolynomial T i p
  let b:=profileFirstPoly3 P hd
  let W:=symbolicZeroStationDyad P hd
  let J:=RationalConic.ProjectiveGroup W
  let rep:=RationalConic.groupRepresentative W
  have hJ:Fintype.card J≤6:=by
    rw [Fintype.card_coe]
    change (RationalConic.projectiveGroups (symbolicZeroStationDyad P hd)).card≤6
    omega
  have hAct(j:J):W (rep j)≠0:=(RationalConic.groupRepresentative_spec W j).1
  have hCover(i:I):W i=0∨∃ j:J,W i∈F∙W (rep j) := by
    cases h:RationalConic.labelGroup W i with
    | none=>exact Or.inl ((RationalConic.labelGroup_none_iff W i).mp h)
    | some j=>exact Or.inr ⟨j,Submodule.mem_span_singleton.mpr
        ⟨RationalConic.labelWeight W i,(RationalConic.labelWeight_spec W i j h).2.symm⟩⟩
  have hEmpty:cAtoms T=∅:=by ext G;simp [mem_cAtoms,hnone G]
  have hAt:(cAtoms T).card≤1:=by rw [hEmpty,Finset.card_empty];omega
  obtain ⟨p,hp,hOpen⟩:=polynomial_all_subset_ranks_open (polynomialDyadColumns a b)
  obtain ⟨eta,hη,hG⟩:=(P.dense_source hm hi hAt) p hp
  have hCover0:=polynomial_ground_dyad_cover a b eta rep (hOpen eta hη) hAct hCover
  have hGood:=profileFirstPoly3_ground_data P hd he hm.1 hnone eta hG
  obtain ⟨⟨c,u0,hc,⟨src⟩⟩,hp0⟩:=hG
  let T':=T.rescaleU c
  let aa:=specializedColumns a eta
  let bb:=specializedColumns b eta
  let w:I→MatThree K:=fun i=>Matrix.vecMulVec (aa i) (bb i)
  let aa':I→Fin 3→K:=fun i=>(T'.U i).mulVec eta
  let bb':I→Fin 3→K:=fun i=>(c i*c i) • bb i
  let w':I→MatThree K:=fun i=>Matrix.vecMulVec (aa' i) (bb' i)
  have ha(i:I):aa i=(T.U i).mulVec eta:=by funext p;exact physicalMaskPolynomial_eval T eta i p
  have ha'(i:I):aa' i=(c i)⁻¹ • aa i:=by
    change ((c i)⁻¹ • T.U i).mulVec eta=_
    rw [Matrix.smul_mulVec,ha]
  have hw'(i:I):w' i=c i • w i:=by
    change Matrix.vecMulVec (aa' i) (bb' i)=_
    rw [ha',show bb' i=(c i*c i) • bb i from rfl,Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,smul_smul]
    rw [show (c i)⁻¹*(c i*c i)=c i from by rw [←mul_assoc,inv_mul_cancel₀ (hc i),one_mul]]
  have hCov':∀ i,w' i=0∨∃ j,w' i∈K∙w' (rep j):=by
    intro i
    simp_rw [hw']
    exact scaled_dyad_group_cover w c hc rep hCover0 i
  have hFinite:(projectiveGroups w').card≤6:=(dyad_group_cover_card_le w' rep hCov').trans hJ
  have hSpan:Module.finrank K (Submodule.span K (Set.range w'))=5:=by
    rw [show w'=(fun i=>c i • w i) from funext hw',scaled_dyad_span_eq w c hc]
    rw [←dyadCode_rank_eq_span]
    exact hGood.2
  have hZ:∀ x y:Fin 3→K,x≠0→y≠0→evalBank aa' x*evalBank bb' y≠0 := by
    intro x y hx hy hz
    apply hGood.1 x y hx hy
    funext i
    have hh:=congrFun hz i
    change dotProduct (aa' i) x*dotProduct (bb' i) y=0 at hh
    rw [ha',show bb' i=(c i*c i) • bb i from rfl,smul_dotProduct,smul_dotProduct] at hh
    change dotProduct (aa i) x*dotProduct (bb i) y=0
    change (c i)⁻¹*dotProduct (aa i) x*((c i*c i)*dotProduct (bb i) y)=0 at hh
    have hfac:(c i)⁻¹*dotProduct (aa i) x*((c i*c i)*dotProduct (bb i) y)=
      c i*(dotProduct (aa i) x*dotProduct (bb i) y):=by field_simp [hc i] <;> ring
    rw [hfac] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hc i)
  have hD(r:Fin 3):(fun i=>bb' i r)∈T'.conductorD eta:=by
    have hbase:(fun i=>bb i r)∈T.conductorD eta:=by
      rw [←profileFirstPoly3_span P hd eta hp0]
      exact Submodule.subset_span ⟨r,rfl⟩
    rw [show T'=T.rescaleU c from rfl,conductorD_rescale_map T eta c hc]
    exact ⟨fun i=>bb i r,hbase,rfl⟩
  have hword:∀ p r,(fun i=>aa' i p*bb' i r)∈T'.gammaLin.range := by
    intro p r
    apply T'.conductorE_le_testCode eta
    have hm':(fun i=>aa' i p)∈T'.maskSpace eta:=by
      refine ⟨Pi.single p 1,?_⟩
      funext i
      rw [T'.maskLin_dot,single_dotProduct,one_mul]
    exact mul_mem_productSpan hm' (hD r)
  obtain ⟨hne,_,_,_⟩:=actual_zeroStation_base_guards src.hm src.hI eta u0 src.heta src.hn src.hdir src.hcol src.hray
  obtain ⟨G,hG'⟩:=generic_finite_zero_station_atom
    (exact_length21_minimal src.hm.1 (by decide) (by decide) (by decide) src.hI.le)
    (by decide) (by decide) (by decide) (pointCapacity_actual_fin3 src.hm.1 src.hI.le)
    eta src.hdir hne bb' hword hZ hSpan hFinite
  have hh:G∈cAtoms T':=(mem_cAtoms T' G).mpr hG'
  rw [show T'=T.rescaleU c from rfl,(rescaleU_cAtoms T c hc).1] at hh
  exact hnone G ((mem_cAtoms T G).mp hh)

set_option pp.fullNames true
#print axioms symbolic_zeroStation_group_ge_seven
end M3Integration
