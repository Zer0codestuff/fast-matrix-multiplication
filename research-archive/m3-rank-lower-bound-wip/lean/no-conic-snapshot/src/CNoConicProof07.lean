import CNoConicProof06
import CNoConicProof03
import CapacityIntegration
import RestrictedConductor
import PhysicalBound
import NormalizedMask
import CNoConicProof01
import StationaryRanks
import CNoConicProof05
import LiteralFiveCapacity
import CNoConicProof04

/- BEGIN ORIGINAL FixedPairEight -/
/-! Fixed/fixed eight-label exclusion, also used after exchanging the
two components of a ten-label first complement. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [DecidableEq L]
variable [Fintype I] [DecidableEq I] [DecidableEq K]

theorem pair_span_two (u v:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K)) :
    Module.finrank K (Submodule.span K ({u,v}:Set (Fin 3→K)))=2 := by
  have he:Set.range (![u,v]:Fin 2→Fin 3→K)={u,v}:=by ext z; simp [or_comm]
  rw [← he,finrank_span_eq_card huv,Fintype.card_fin]

theorem pair_span_annihilator (u v:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K)) :
    ∃ r:Fin 3→K,r≠0 ∧ Submodule.span K ({u,v}:Set (Fin 3→K))=(dotLin r).ker := by
  obtain ⟨r,hr,hru,hrv⟩:=independent_pair_annihilator u v huv
  have hh:=nonzeroForm_ker_finrank (dotLin r) (fun he=>hr (dotLin_injective (by simpa using he)))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  refine ⟨r,hr,Submodule.eq_of_le_of_finrank_le ?_ (by have he:=pair_span_two u v huv; omega)⟩
  apply Submodule.span_le.mpr
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact LinearMap.mem_ker.mpr hru
  · exact LinearMap.mem_ker.mpr hrv

theorem fixed_pair_eight_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta f g:Fin 3→L) (u v p b:Fin 3→K) (x y z w:L)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hxy:LinearIndependent K (![x,y]:Fin 2→L))
    (hp:p≠0) (hb:b≠0) (hz:z≠0) (hw:w≠0)
    (hη:∀ j,eta j=u j • x+v j • y)
    (hf:∀ j,f j=p j • z) (hg:∀ j,g j=b j • w)
    (hcover:∀ i,normalEvaluation (K:=K) eta f (T.U i)*normalEvaluation (K:=K) eta g (T.U i)=0)
    (h8:(Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)).card=8) :
    False := by
  classical
  let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)
  let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
  have hH:Module.finrank K H=2:=pair_span_two u v huv
  have hfixed:∀ i∉G,T.alpha (Matrix.vecMulVec u p) i=0 ∧ T.alpha (Matrix.vecMulVec v p) i=0 := by
    intro i hi
    have hz0:normalEvaluation (K:=K) eta f (T.U i)=0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact constant_normal_line_equations T eta f u v p x y z hη hf hxy hz i hz0
  have hother:∀ i∈G,T.alpha (Matrix.vecMulVec u b) i=0 ∧ T.alpha (Matrix.vecMulVec v b) i=0 := by
    intro i hi
    exact constant_normal_line_equations T eta g u v b x y w hη hg hxy hw i
      ((mul_eq_zero.mp (hcover i)).resolve_left (Finset.mem_filter.mp hi).2)
  have hbp:=constant_normals_independent h G u p b (huv.ne_zero 0) hp hb
    (fun i hi=>(hfixed i hi).1) (fun i hi=>(hother i hi).1)
  obtain ⟨R,hR,hbR,hdisj⟩:=complementary_rowplane_from_independent p b hp hb hbp
  obtain ⟨r,hr,hHker⟩:=pair_span_annihilator u v huv
  obtain ⟨hE,hact⟩:=effective_constant_thin_family T eta f u v p x y z hp hxy hz hη hf
  have hG8:G.card=8:=h8
  have hc:=thinFamily_count h.reverse (by omega) p hp H hH G hE (by omega) hact
  have hWpoint:=thinFamily_native_U_bank h.reverse p hp H hH G hE
  have hWrow:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G :=
    transpose_labelSpan_column_to_row T.W G _ hWpoint
  rcases hc with hsmall|hbad
  · have hW5:Module.finrank K (activeU T.rotate.rotate G)=5 := by
      have hh:=transpose_labelSpan_finrank T.W G
      exact hh ▸ hsmall.2.1
    have hplane:∀ i∈G,T.V i∈columnBank H := by
      intro i hi
      simpa [MatrixTape.reverse] using hsmall.2.2 i hi
    obtain ⟨D⟩:=exists_eight_stationary_frame h hI G hG8 p r hp hr H R hH hR hHker hdisj hW5 hWrow hplane
    exact eight_fixed_stationary_exclusion h _ H R hH D b hb hbR
      (fun a ha i hi=>alpha_line_coefficients_span T u v b i
        (hother i (by simpa using hi)).1 (hother i (by simpa using hi)).2 a ha)
  · omega

#print axioms pair_span_two
#print axioms pair_span_annihilator
#print axioms fixed_pair_eight_impossible
end M3NoConic
/- END ORIGINAL FixedPairEight -/
/- BEGIN ORIGINAL NoQuadraticProductSpan -/
/-! Exact bridge from the absence of ternary quadratic equations to
the six-dimensional coordinatewise-square code used by the conductor
proofs. This module is independent of the no-conic degeneration
argument; it discharges the linear-algebra interface once the generic
open condition is known. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native
variable {K I:Type*} [Field K] [Fintype I]

def quadPair (j:Fin 6) : Fin 3×Fin 3 :=
  ![(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)] j

def quadEvalWord (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (j:Fin 6) : I→K :=
  (T.maskLin eta (Pi.single (quadPair j).1 1)) *
  (T.maskLin eta (Pi.single (quadPair j).2 1))

theorem quadEvalWord_formula
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (j:Fin 6) (i:I) :
    quadEvalWord T eta j i=
      ((T.U i).mulVec eta) (quadPair j).1*((T.U i).mulVec eta) (quadPair j).2 := by
  simp [quadEvalWord,MatrixTape.maskLin_dot,dotProduct,Pi.single_apply]

theorem quad_eval_word_sum
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta:Fin 3→K) (c:Fin 6→K) (i:I) :
    quad c ((T.U i).mulVec eta)=∑ j,c j*quadEvalWord T eta j i := by
  simp [quad,Fin.sum_univ_succ,quadEvalWord_formula,quadPair]
  ring

theorem productSpan_eq_quadratic_words
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) :
    productSpan (T.maskSpace eta) (T.maskSpace eta)=
      Submodule.span K (Set.range (quadEvalWord T eta)) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨m,hm,n,hn,rfl⟩
    obtain ⟨a,rfl⟩:=hm
    obtain ⟨b,rfl⟩:=hn
    let c:Fin 6→K:=![a 0*b 0,a 1*b 1,a 2*b 2,
      a 0*b 1+a 1*b 0,a 0*b 2+a 2*b 0,a 1*b 2+a 2*b 1]
    have he: (T.maskLin eta a)*(T.maskLin eta b)=∑ j,c j • quadEvalWord T eta j := by
      funext i
      simp only [Pi.mul_apply,MatrixTape.maskLin_dot,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← quad_eval_word_sum]
      simp [quad,c,dotProduct,Fin.sum_univ_three]
      ring
    rw [he]
    exact Submodule.sum_mem _ (fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro w ⟨j,rfl⟩
    exact mul_mem_productSpan ⟨_,rfl⟩ ⟨_,rfl⟩

theorem no_quadric_productSpan_six
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hn:∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0) :
    Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6 := by
  have hli:LinearIndependent K (quadEvalWord T eta) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have hh:c=0 := hn c (fun i=>by
      rw [quad_eval_word_sum]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hc i)
    intro j
    exact congrFun hh j
  rw [productSpan_eq_quadratic_words,finrank_span_eq_card hli,Fintype.card_fin]


theorem no_quadric_rescaleU
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (s:I→K) (hs:∀ i,s i≠0)
    (hn:∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0) :
    ∀ c:Fin 6→K,(∀ i,quad c (((T.rescaleU s).U i).mulVec eta)=0)→c=0 := by
  intro c hc
  apply hn c
  intro i
  have hh:=hc i
  change quad c (((s i)⁻¹ • T.U i).mulVec eta)=0 at hh
  rw [Matrix.smul_mulVec,quad_smul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (inv_ne_zero (hs i)))

theorem no_quadric_rescaleU_productSpan_six
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (s:I→K) (hs:∀ i,s i≠0)
    (hn:∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0) :
    Module.finrank K (productSpan ((T.rescaleU s).maskSpace eta) ((T.rescaleU s).maskSpace eta))=6 :=
  no_quadric_productSpan_six (T.rescaleU s) eta (no_quadric_rescaleU T eta s hs hn)

#print axioms no_quadric_rescaleU
#print axioms no_quadric_rescaleU_productSpan_six
#print axioms quadEvalWord_formula
#print axioms quad_eval_word_sum
#print axioms productSpan_eq_quadratic_words
#print axioms no_quadric_productSpan_six
end M3NoConic
/- END ORIGINAL NoQuadraticProductSpan -/
/- BEGIN ORIGINAL GaugeConicBridge -/
/-! An arbitrary invertible gauge of the standard smooth conic defines
a nonzero six-coefficient quadratic form, in every characteristic.
Thus the all-quadrics generic open supplies the weaker smooth-gauge
obstruction used by the rank-four conductor classification. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation
variable {K I:Type*} [Field K] [Fintype I]

def gaugeCoordinate (F:(Fin 3→K)→ₗ[K](Fin 3→K)) (j:Fin 3) : Fin 3→K :=
  fun k=>F (Pi.single k 1) j

theorem gaugeCoordinate_dot (F:(Fin 3→K)→ₗ[K](Fin 3→K))
    (j:Fin 3) (v:Fin 3→K) :
    F v j=dotProduct (gaugeCoordinate F j) v := by
  classical
  have he:v=∑ k:Fin 3,v k • Pi.single k (1:K) := by
    funext l
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  nth_rw 1 [he]
  rw [map_sum]
  simp_rw [map_smul]
  simp [Finset.sum_apply,Pi.smul_apply,gaugeCoordinate,dotProduct,mul_comm]

def conicPullbackCoefficients
    (F:(Fin 3→K)→ₗ[K](Fin 3→K)) : Fin 6→K :=
  let a:=gaugeCoordinate F 0
  let b:=gaugeCoordinate F 1
  let d:=gaugeCoordinate F 2
  ![a 0*d 0-b 0^2,a 1*d 1-b 1^2,a 2*d 2-b 2^2,
    a 0*d 1+a 1*d 0-b 0*b 1-b 1*b 0,
    a 0*d 2+a 2*d 0-b 0*b 2-b 2*b 0,
    a 1*d 2+a 2*d 1-b 1*b 2-b 2*b 1]

theorem conicPullbackCoefficients_quad
    (F:(Fin 3→K)→ₗ[K](Fin 3→K)) (v:Fin 3→K) :
    quad (conicPullbackCoefficients F) v=F v 0*F v 2-(F v 1)^2 := by
  rw [gaugeCoordinate_dot F 0,gaugeCoordinate_dot F 2,gaugeCoordinate_dot F 1]
  simp [quad,conicPullbackCoefficients,dotProduct,Fin.sum_univ_three]
  ring

theorem invertible_conicPullback_nonzero
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) :
    conicPullbackCoefficients A.symm.toLinearMap≠0 := by
  intro he
  let e:Fin 3→K:=Pi.single (1:Fin 3) 1
  have hh:=conicPullbackCoefficients_quad A.symm.toLinearMap (A e)
  rw [he] at hh
  change quad 0 (A e)=(A.symm (A e)) 0*(A.symm (A e)) 2-(A.symm (A e) 1)^2 at hh
  simp [quad,e,Pi.single_apply] at hh

theorem no_quadric_no_smooth_gauge
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K)
    (hn:∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K)) :
    ∃ i,(A.symm ((T.U i).mulVec eta)) 0*(A.symm ((T.U i).mulVec eta)) 2-
      (A.symm ((T.U i).mulVec eta) 1)^2≠0 := by
  by_contra! h
  let c:=conicPullbackCoefficients A.symm.toLinearMap
  have hz:c=0 := hn c (fun i=>by
    change quad (conicPullbackCoefficients A.symm.toLinearMap) ((T.U i).mulVec eta)=0
    rw [conicPullbackCoefficients_quad]
    exact h i)
  exact invertible_conicPullback_nonzero A hz

#print axioms gaugeCoordinate_dot
#print axioms conicPullbackCoefficients_quad
#print axioms invertible_conicPullback_nonzero
#print axioms no_quadric_no_smooth_gauge
end M3NoConic
/- END ORIGINAL GaugeConicBridge -/
/- BEGIN ORIGINAL TenExteriorMask -/
/-! The ten-label thin complement has precisely one nonzero exterior
row direction. Its full native six-dimensional column-plane bank
leaves at most one exterior coordinate, and sharp plane8 prevents
that remaining coordinate from vanishing. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem ten_exterior_mask_rank_one
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (G:Finset I) (hn:G.card=10)
    (p:Fin 3→K) (hp:p≠0)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (hpeq:H=(dotLin p).ker)
    (hbank:columnBank H≤activeU T G) (h7:Module.finrank K (activeU T G)≤7) :
    Module.finrank K (labelSpan (K:=K) (fun i=>leftApply p (T.U i)) G)=1 := by
  classical
  let A:=activeU T G
  let F: A→ₗ[K] (Fin 3→K):=(leftApply p).domRestrict A
  let N:=columnBank (Q:=Fin 3) H
  have hN:Module.finrank K N=6 := by unfold N; rw [columnBank_finrank,Fintype.card_fin,hH]
  have hker : N≤F.ker.map A.subtype := by
    intro M hM
    refine ⟨⟨M,hbank hM⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    change leftApply p M=0
    funext j
    have hh := hM j
    rw [hpeq] at hh
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using LinearMap.mem_ker.mp hh
  have hdimk:Module.finrank K N≤Module.finrank K F.ker := by
    have hh:=Submodule.finrank_mono hker
    rwa [← (Submodule.equivMapOfInjective A.subtype Subtype.val_injective F.ker).finrank_eq] at hh
  have hdim:=LinearMap.finrank_range_add_finrank_ker F
  have hmap: F.range=labelSpan (K:=K) (fun i=>leftApply p (T.U i)) G := by
    have h':F.range=A.map (leftApply p) := by
      ext z
      constructor
      · rintro ⟨v,rfl⟩; exact ⟨v.val,v.property,rfl⟩
      · rintro ⟨v,hv,rfl⟩; exact ⟨⟨v,hv⟩,rfl⟩
    rw [h']
    unfold A activeU labelSpan
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨T.U i,⟨i,rfl⟩,rfl⟩
  have hpos:0<Module.finrank K F.range := by
    by_contra! hzero
    have hbot:F.range=⊥:=Submodule.finrank_eq_zero.mp (by omega)
    have hplane:∀ i∈G,T.U i∈columnBank H := by
      intro i hi j
      have hv: F ⟨T.U i,activeU_mem T G i hi⟩∈F.range := ⟨_,rfl⟩
      rw [hbot,Submodule.mem_bot] at hv
      change leftApply p (T.U i)=0 at hv
      rw [hpeq]
      apply LinearMap.mem_ker.mpr
      simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using congrFun hv j
    have hc:=exact_plane_capacity8 h hI H hH G hplane
    omega
  rw [hmap] at hdim hpos
  change Module.finrank K A≤7 at h7
  omega

#print axioms ten_exterior_mask_rank_one
end M3NoConic
/- END ORIGINAL TenExteriorMask -/
/- BEGIN ORIGINAL PlanePointSum -/
/-! Full physical column-plane plus a full different row pointbank
forces dimension at least seven. No ordinary four-dimensional literal
capacity is used. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem columnPlane_plus_rowPoint_ge_seven
    (N:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (r:Fin 3→K) (hr:r≠0)
    (hcol:columnBank H≤N) (hrow:rowOnlyBank (K∙r)≤N) :
    7≤Module.finrank K N := by
  have hh:Module.finrank K (columnBank (Q:=Fin 3) H)=6 := by
    rw [columnBank_finrank,Fintype.card_fin,hH]
  have hproper:H<⊤ := lt_of_le_of_ne le_top (fun he=>by
    rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hH
    omega)
  obtain ⟨v,_,hv⟩:=exists_mem_notMem_of_lt hproper
  have hn:Matrix.vecMulVec v r∈N := hrow (fun j=>Submodule.mem_span_singleton.mpr ⟨v j,rfl⟩)
  have hc:Matrix.vecMulVec v r∉columnBank (Q:=Fin 3) H := by
    intro he
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hr
    have hh':(r j) • v∈H := by
      have hh'' := he j
      convert hh'' using 1
      funext k
      simp [Matrix.vecMulVec_apply,mul_comm]
    have hv':v∈H := by
      have hx:=Submodule.smul_mem H (r j)⁻¹ hh'
      rw [smul_smul,inv_mul_cancel₀ hj,one_smul] at hx
      exact hx
    exact hv hv'
  have hlt:columnBank H<N := lt_of_le_of_ne hcol (fun he=>hc (he ▸ hn))
  have hd:=Submodule.finrank_lt_finrank_of_lt hlt
  omega

#print axioms columnPlane_plus_rowPoint_ge_seven
end M3NoConic
/- END ORIGINAL PlanePointSum -/
/- BEGIN ORIGINAL TenFixedGeometry -/
/-! Final ten-label fixed/fixed branch: the exterior V mask of the
small bank has one row direction, giving an entire native column
plane in the large W bank. The second fixed normal adds a full
rowpoint, hence dimension at least seven. This discharges the large
second-thin obstruction (support ten or eleven). -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem rank_one_span_contains_all
    (v:I→(Fin 3→K)) (G:Finset I)
    (h1:Module.finrank K (labelSpan (K:=K) v G)=1) :
    ∃ b:Fin 3→K,b≠0 ∧ ∀ i∈G,v i∈K∙b := by
  let X:=labelSpan (K:=K) v G
  have hn:X≠⊥ := by intro he; change Module.finrank K X=1 at h1; rw [he,finrank_bot] at h1; omega
  obtain ⟨b,hb,hb0⟩:=(Submodule.ne_bot_iff _).mp hn
  have he:K∙b=X := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hb) (by rw [finrank_span_singleton hb0]; exact h1.le)
  exact ⟨b,hb0,fun i hi=>he.symm ▸ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩:v i∈X)⟩

theorem exterior_mask_plane_native_W
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (r b:Fin 3→K) (hr:r≠0) (hb:b≠0)
    (hmask:∀ i∈G,leftApply r (T.V i)∈K∙b) :
    columnBank (dotLin b).ker≤activeU T.rotate.rotate (Finset.univ\G) := by
  classical
  let H:=(dotLin b).ker
  let J:=Finset.univ\G
  let E:=doubleBank H (K∙r)
  have he:∀ C∈E,∃ s∈H,C=Matrix.vecMulVec s r := by
    intro C hC
    obtain ⟨s,rfl⟩:=rowBank_outer r C hC.2
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hr
    have hh:(r q) • s∈H := by
      have heq : (r q) • s=(fun p=>Matrix.vecMulVec s r p q) := by
        funext p; simp [Matrix.vecMulVec_apply,mul_comm]
      rw [heq]
      exact hC.1 q
    refine ⟨s,?_,rfl⟩
    have hv:=Submodule.smul_mem H (r q)⁻¹ hh
    rwa [smul_smul,inv_mul_cancel₀ hq,one_smul] at hv
  have hE:supported T.rotate.rotate J E := by
    intro C hC i hi
    have hiG:i∈G:=by simpa [J] using hi
    obtain ⟨s,hs,rfl⟩:=he C hC
    have hh:=gamma_outer_wRow T.rotate.rotate s r i
    change T.rotate.rotate.gamma (Matrix.vecMulVec s r) i=dotProduct (Matrix.vecMul r (T.V i)) s at hh
    rw [← leftApply_eq_vecMul] at hh
    rw [hh]
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hmask i hiG)
    rw [← hc,smul_dotProduct]
    have hs0:dotProduct b s=0:=LinearMap.mem_ker.mp hs
    rw [hs0,smul_zero]
  have hcol:H≤colAggregate E := by
    intro s hs
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hr
    have htest:Matrix.vecMulVec s r∈E:=outer_mem_doubleBank hs (Submodule.subset_span (by simp))
    have hh:(fun k=>Matrix.vecMulVec s r k q)∈colAggregate E:=Submodule.subset_span ⟨_,htest,q,rfl⟩
    have he':(r q)⁻¹ • (fun k=>Matrix.vecMulVec s r k q)=s := by
      funext k
      simp only [Pi.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      rw [mul_left_comm,inv_mul_cancel₀ hq,mul_one]
    rw [← he']
    exact Submodule.smul_mem _ _ hh
  exact le_trans (fun M hM j=>hcol (hM j)) (columnBank_le_activeU h.rotate.rotate J E hE)

theorem big_W_has_second_rowpoint
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (a b:Fin 3→K) (ha:a≠0)
    (hzero:∀ i∈G,T.alpha (Matrix.vecMulVec a b) i=0) :
    rowOnlyBank (K∙b)≤activeU T.rotate.rotate (Finset.univ\G) := by
  let J:=Finset.univ\G
  let E:=K∙(Matrix.vecMulVec a b)
  have hE:supported T.rotate J E := by
    intro C hC i hi
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hC
    change T.alphaLin (c • Matrix.vecMulVec a b) i=0
    rw [map_smul,Pi.smul_apply]
    change c • T.alpha (Matrix.vecMulVec a b) i=0
    rw [hzero i (by simpa [J] using hi),smul_zero]
  have hrow:K∙b≤rowAggregate E := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
    have hh:(fun j=>Matrix.vecMulVec a b p j)∈rowAggregate E:=Submodule.subset_span
      ⟨(Matrix.vecMulVec a b).transpose,⟨Matrix.vecMulVec a b,Submodule.subset_span (by simp),rfl⟩,p,rfl⟩
    have he:(a p)⁻¹ • (fun j=>Matrix.vecMulVec a b p j)=b := by
      funext j
      simp [Matrix.vecMulVec_apply,← mul_assoc,hp]
    rw [← he]
    exact Submodule.smul_mem _ _ hh
  exact le_trans (fun M hM j=>hrow (hM j)) (rowOnlyBank_le_activeV h.rotate J E hE)

theorem ten_fixed_large_W_rank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (G:Finset I) (h10:G.card=10)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (r:Fin 3→K) (hr:r≠0) (hHker:H=(dotLin r).ker)
    (hVcol:columnBank H≤activeU T.rotate G) (hV7:Module.finrank K (activeV T G)≤7)
    (a b:Fin 3→K) (ha:a≠0) (hb:b≠0)
    (hzero:∀ i∈G,T.alpha (Matrix.vecMulVec a b) i=0) :
    7≤Module.finrank K (activeU T.rotate.rotate (Finset.univ\G)) := by
  have h1:=ten_exterior_mask_rank_one h.rotate (by omega) G h10 r hr H hH hHker hVcol hV7
  obtain ⟨c,hc,hmask⟩:=rank_one_span_contains_all (fun i=>leftApply r (T.V i)) G h1
  have hH':Module.finrank K (dotLin c).ker=2:=by
    have hh:=nonzeroForm_ker_finrank (dotLin c) (fun he=>hc (dotLin_injective (by simpa using he)))
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  exact columnPlane_plus_rowPoint_ge_seven _ _ hH' b hb
    (exterior_mask_plane_native_W h G r c hr hc hmask) (big_W_has_second_rowpoint h G a b ha hzero)

#print axioms rank_one_span_contains_all
#print axioms exterior_mask_plane_native_W
#print axioms big_W_has_second_rowpoint
#print axioms ten_fixed_large_W_rank
end M3NoConic
/- END ORIGINAL TenFixedGeometry -/
/- BEGIN ORIGINAL SecondThinLarge -/
/-! Final large complementary thin support: eleven active labels
violate the irrelevant-projection rank budget if the untouched held
bank is full and the output bank has dimension at least seven. Ten
active labels retain at least eight held dimensions, so their output
bank lies in dimension at most five, violating actual literal cap5. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I V:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem literal_span_erase_rank_lower
    (v:I→V) (G:Finset I) (i:I) (hi:i∈G) :
    Module.finrank K (labelSpan (K:=K) v G)≤
      Module.finrank K (labelSpan (K:=K) v (G.erase i))+1 := by
  have he:labelSpan (K:=K) v G=labelSpan (K:=K) v (G.erase i)⊔K∙(v i) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change v j.val∈labelSpan (K:=K) v (G.erase i)⊔K∙(v i)
      by_cases hj:j.val=i
      · rw [hj]
        have hle:K∙(v i)≤labelSpan (K:=K) v (G.erase i)⊔K∙(v i):=le_sup_right
        exact hle (Submodule.subset_span (by simp))
      · have hle:labelSpan (K:=K) v (G.erase i)≤labelSpan (K:=K) v (G.erase i)⊔K∙(v i):=le_sup_left
        exact hle (Submodule.subset_span ⟨⟨j.val,Finset.mem_erase.mpr ⟨hj,j.property⟩⟩,rfl⟩)
    · apply sup_le
      · apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact Submodule.subset_span ⟨⟨j.val,Finset.mem_of_mem_erase j.property⟩,rfl⟩
      · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  have hh:=Submodule.finrank_sup_add_finrank_inf_eq (labelSpan (K:=K) v (G.erase i)) (K∙(v i))
  have hs:Module.finrank K (K∙v i)≤1 := by
    by_cases hz:v i=0
    · rw [hz,Submodule.span_zero_singleton,finrank_bot]; omega
    · rw [finrank_span_singleton hz]
  rw [← he] at hh
  omega

theorem large_second_thin_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (J G:Finset I) (hJ:J.card=11) (hG:G⊆J) (h10:10≤G.card)
    (hV:Module.finrank K (activeV T J)=9) (hU:7≤Module.finrank K (activeU T J))
    (s:Fin 3→K) (hs:s≠0) (R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2)
    (hE:supported T G (thinFamily s R)) (hact:∀ i∈G,coeffForm T (thinFamily s R) i≠0) :
    False := by
  classical
  obtain ⟨C,hC,hγ⟩:=supported_generic_coefficient_slice T G (thinFamily s R) hact
  let N:=pointBank (Q:=Fin 3) s
  obtain ⟨π,hπzero,hπdiff⟩:=exists_test_complement_map N
  have hN:Module.finrank K N=3 := by
    unfold N pointBank
    rw [columnBank_finrank,Fintype.card_fin,finrank_span_singleton hs,mul_one]
  have hπfix:∀ B:Matrix (Fin 3) (Fin 3) K,π (C*B)=0 :=
    fun B=>hπzero _ (thinFamily_native_projection s R C hC B)
  have hbudget:=irrelevant_U_projection_budget h C G hγ (hE C hC) π hπfix
  have hleN:=thinFamily_native_U_bank h s hs R hR G hE
  have hdim:=quotient_bank_dimension T G N hleN π hπzero hπdiff
  rw [hN] at hdim
  by_cases he:G=J
  · rw [he,hJ,hV] at hbudget
    rw [he] at hdim
    omega
  · have hltG:G.card<J.card:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hG,he⟩)
    have hG10:G.card=10 := by omega
    obtain ⟨i,hi,hni⟩:=(Finset.ssubset_iff_of_subset hG).mp (Finset.ssubset_iff_subset_ne.mpr ⟨hG,he⟩)
    have hg:G=J.erase i := by
      apply Finset.eq_of_subset_of_card_le
      · intro j hj
        exact Finset.mem_erase.mpr ⟨fun hz=>hni (hz ▸ hj),hG hj⟩
      · rw [Finset.card_erase_of_mem hi,hJ,hG10]
    have hV8:=literal_span_erase_rank_lower (K:=K) T.V J i hi
    change Module.finrank K (activeV T J)≤Module.finrank K (activeV T (J.erase i))+1 at hV8
    rw [← hg,hV] at hV8
    have h5:Module.finrank K (activeU T G)≤5 := by omega
    have h9:=literalFiveCapacity_W h.rotate (by simp) (by simp) (by simp) hI G h5
    omega

#print axioms literal_span_erase_rank_lower
#print axioms large_second_thin_impossible
end M3NoConic
/- END ORIGINAL SecondThinLarge -/
/- BEGIN ORIGINAL LineCoverFinal -/
/-! Close the only remaining degeneration source: an arbitrary
two-dimensional source line covered by two linear normal components.
The majority component is fixed, exact residual counts are 8 or 10,
and the fixed/mixed stationary terminal and large second-thin
obstructions exhaust both possibilities. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
universe u v
variable {K L:Type u} {I:Type v} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [DecidableEq L]
variable [Fintype I] [DecidableEq I] [DecidableEq K]

theorem constant_normal_physical_coefficients
    (f:Fin 3→L) (hf:f≠0) (z:L) (hz:z≠0) (hspan:∀ j,f j∈K∙z) :
    ∃ b:Fin 3→K,b≠0 ∧ ∀ j,f j=b j • z := by
  choose b hb using fun j=>Submodule.mem_span_singleton.mp (hspan j)
  have hb0:b≠0 := by
    intro he
    apply hf
    funext j
    rw [← hb j,he,Pi.zero_apply,zero_smul]; rfl
  exact ⟨b,hb0,fun j=>(hb j).symm⟩

theorem fixed_pair_ten_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta f g:Fin 3→L) (u v p b:Fin 3→K) (x y z w:L)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hxy:LinearIndependent K (![x,y]:Fin 2→L))
    (hp:p≠0) (hb:b≠0) (hz:z≠0) (hw:w≠0) (hg0:g≠0)
    (hη:∀ j,eta j=u j • x+v j • y)
    (hf:∀ j,f j=p j • z) (hg:∀ j,g j=b j • w)
    (hcover:∀ i,normalEvaluation (K:=K) eta f (T.U i)*normalEvaluation (K:=K) eta g (T.U i)=0)
    (h10:(Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)).card=10) :
    False := by
  classical
  let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)
  let J:=Finset.univ\G
  let G' := Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta g (T.U i)≠0)
  let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
  have hG10:G.card=10:=h10
  have hH:Module.finrank K H=2:=pair_span_two u v huv
  have hJ11:J.card=11:=by rw [show J=Finset.univ\G from rfl,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI,hG10]
  have hG'J:G'⊆J := by
    intro i hi
    have hh:normalEvaluation (K:=K) eta f (T.U i)=0 :=
      (mul_eq_zero.mp (hcover i)).resolve_right (Finset.mem_filter.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hiG=>(Finset.mem_filter.mp hiG).2 hh⟩
  have hother:∀ i∈G,T.alpha (Matrix.vecMulVec u b) i=0 ∧ T.alpha (Matrix.vecMulVec v b) i=0 := by
    intro i hi
    exact constant_normal_line_equations T eta g u v b x y w hη hg hxy hw i
      ((mul_eq_zero.mp (hcover i)).resolve_left (Finset.mem_filter.mp hi).2)
  obtain ⟨_,hVcol,hVlarge,hcases⟩:=constant_majority_thin_frame h hI eta f g u v p x y z hp hg0 hz huv hxy hη hf hcover (by omega)
  rcases hcases with h8|hcase
  · omega
  have hV7:=hcase.2.2.1
  obtain ⟨r,hr,hHker⟩:=pair_span_annihilator u v huv
  have hWlarge:=ten_fixed_large_W_rank h hI G hG10 H hH r hr hHker hVcol hV7 u b (huv.ne_zero 0) hb
    (fun i hi=>(hother i hi).1)
  obtain ⟨hEG',hactG'⟩:=effective_constant_thin_family T eta g u v b x y w hb hxy hw hη hg
  by_cases hn:10≤G'.card
  · have hV9:Module.finrank K (activeV T.reverse J)=9 := by
      have hh:=transpose_labelSpan_finrank T.V J
      change Module.finrank K (activeV T.reverse J)=Module.finrank K (activeV T J) at hh
      rw [hh,hVlarge,finrank_top,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one]
    have hU7:7≤Module.finrank K (activeU T.reverse J):=by
      have hh:=transpose_labelSpan_finrank T.W J
      change Module.finrank K (activeU T.reverse J)=Module.finrank K (activeU T.rotate.rotate J) at hh
      rwa [hh]
    exact large_second_thin_impossible h.reverse (by omega) J G' hJ11 hG'J hn hV9 hU7 b hb H hH hEG' hactG'
  · have hc:=thinFamily_count h.reverse (by omega) b hb H hH G' hEG' (by omega) hactG'
    have h8:G'.card=8:=by rcases hc with h8|h10'; exact h8.1; omega
    exact fixed_pair_eight_impossible h hI eta g f u v b p x y w z huv hxy hb hp hw hz hη hg hf
      (fun i=>by rw [mul_comm]; exact hcover i) h8

theorem fixed_majority_line_cover_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta f g:Fin 3→L) (heta:Module.finrank K (Submodule.span K (Set.range eta))=2)
    (hf:f≠0) (hg:g≠0)
    (hcover:∀ i,normalEvaluation (K:=K) eta f (T.U i)*normalEvaluation (K:=K) eta g (T.U i)=0)
    (h10:(Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)).card≤10) :
    False := by
  classical
  let G₀:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)=0)
  let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)
  have hG₀:11≤G₀.card := by
    have he:Finset.univ\G=G₀:=by ext i; simp [G,G₀]
    have hh:(Finset.univ\G).card=21-G.card:=by rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI]
    rw [he] at hh
    change G.card≤10 at h10
    omega
  obtain ⟨u,v,p,x,y,z,huv,hxy,hp,hz,⟨j,k,hx,hy,hj,hk⟩,hη,hfconst,_⟩:=
    majority_line_fixed_physical_normal h (by omega) eta f hf heta G₀ hG₀
      (fun i hi=>(Finset.mem_filter.mp hi).2)
  let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
  have hH:Module.finrank K H=2:=pair_span_two u v huv
  have hsmallα:∀ i∉G,T.alpha (Matrix.vecMulVec u p) i=0 ∧ T.alpha (Matrix.vecMulVec v p) i=0 := by
    intro i hi
    have hzero:normalEvaluation (K:=K) eta f (T.U i)=0:=by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    exact constant_normal_line_equations T eta f u v p x y z hη hfconst hxy hz i hzero
  obtain ⟨hWrow,hVcol,hVlarge,hcase⟩:=constant_majority_thin_frame h hI eta f g u v p x y z hp hg hz huv hxy hη hfconst hcover h10
  rcases hcase with h8|h10'
  · have hsharp:=h8.2.2.2
    rcases low_normal_shadow_classification eta g hg j k hj hk hsharp with hconst|hmoving
    · obtain ⟨w,hw,hgspan⟩:=hconst
      obtain ⟨b,hb,hgconst⟩:=constant_normal_physical_coefficients g hg w hw hgspan
      exact fixed_pair_eight_impossible h hI eta f g u v p b x y z w huv hxy hp hb hz hw hη hfconst hgconst hcover h8.1
    · obtain ⟨w,w',hw,hw',hrel,hli,hspan⟩:=hmoving
      obtain ⟨b,a,hba,hg'⟩:=span_pair_coordinates_independent g w' w hli hspan
      have hab:=flip_pair_linearIndependent b a hba
      have hgconst:∀ j,g j=a j • w+b j • w':=fun j=>by rw [hg',add_comm]
      rw [← hx,← hy] at hrel
      have hproducts:=three_line_products_independent x y w w' (by rwa [hx]) (by rwa [hx,hy]) hw hrel
      have hmix:∀ i∈G,∀ n,T.alpha (symTests u v a b n) i=0 := by
        intro i hi
        have hzero:normalEvaluation (K:=K) eta g (T.U i)=0 :=
          (mul_eq_zero.mp (hcover i)).resolve_left (Finset.mem_filter.mp hi).2
        have hh:=source_line_normal_coefficients T eta g u v a b x y w w' hη hgconst hrel i
        rw [hzero] at hh
        have he:(∑ n:Fin 3,T.alpha (symTests u v a b n) i • (![x*w,y*w,y*w']:Fin 3→L) n)=0 := by
          simpa [Fin.sum_univ_three] using hh.symm
        exact (Fintype.linearIndependent_iff.mp hproducts) _ he
      let R:=Submodule.span K ({a,b}:Set (Fin 3→K))
      have hpR:p∉R:=mixed_normal_avoids_fixed_normal h G u v p a b huv hp hsmallα hmix
      have hRdisj:(K∙p)⊓R=⊥ := by
        apply bot_unique
        intro q hq
        obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hq.1
        by_cases hc:c=0
        · rw [hc,zero_smul]; exact Submodule.zero_mem _
        · exfalso
          apply hpR
          have hh:=Submodule.smul_mem R c⁻¹ hq.2
          rwa [smul_smul,inv_mul_cancel₀ hc,one_smul] at hh
      have hR:Module.finrank K R=2:=pair_span_two a b hab
      obtain ⟨r,hr,hHker⟩:=pair_span_annihilator u v huv
      obtain ⟨D⟩:=exists_eight_stationary_frame h hI G h8.1 p r hp hr H R hH hR hHker hRdisj
        h8.2.1 hWrow h8.2.2.1
      obtain ⟨σ,hσsmall⟩:=mixed_skew_functional T G H R u v a b huv hab rfl rfl hmix
      exact eight_mixed_stationary_exclusion h G p hp H R hR hRdisj h8.2.1 hWrow u v huv rfl D σ hσsmall
  · obtain ⟨w,hw,hspan⟩:=rank_two_normal_fixed eta g hg j k hj hk h10'.2.2.2
    obtain ⟨b,hb,hgconst⟩:=constant_normal_physical_coefficients g hg w hw hspan
    exact fixed_pair_ten_impossible h hI eta f g u v p b x y z w huv hxy hp hb hz hw hg hη hfconst hgconst hcover h10'.1

theorem no_two_normal_cover_on_line
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21) :
    NoTwoNormalCoverOnLine T := by
  classical
  intro L hL hLa hKL eta f g heta hf hg hcover
  let F:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)=0)
  let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta g (T.U i)=0)
  have hc:F∪G=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    rcases mul_eq_zero.mp (hcover i) with hfi|hgi
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfi⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hgi⟩)
  have hdim:=Finset.card_union_le (s:=F) (t:=G)
  rw [hc,Finset.card_univ,hI] at hdim
  by_cases hF:11≤F.card
  · have he:Finset.univ\F=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0):=by ext i; simp [F]
    have hh:(Finset.univ\F).card=21-F.card:=by rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI]
    rw [he] at hh
    exact fixed_majority_line_cover_impossible h hI eta f g heta hf hg hcover (by omega)
  · have he:Finset.univ\G=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta g (T.U i)≠0):=by ext i; simp [G]
    have hh:(Finset.univ\G).card=21-G.card:=by rw [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI]
    rw [he] at hh
    exact fixed_majority_line_cover_impossible h hI eta g f heta hg hf (fun i=>by rw [mul_comm]; exact hcover i) (by omega)

theorem generic_no_quadric_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21) :
    ∃ p:SourceRing K,p≠0 ∧
      ∀ eta:Fin 3→K,MvPolynomial.eval eta p≠0→
        ∀ c:Fin 6→K,(∀ i,quad c ((T.U i).mulVec eta)=0)→c=0 :=
  generic_no_quadric_open_of_line_exclusion h hI (no_two_normal_cover_on_line h hI)

#print axioms fixed_pair_ten_impossible
#print axioms fixed_majority_line_cover_impossible
#print axioms no_two_normal_cover_on_line
#print axioms generic_no_quadric_open
end M3NoConic
/- END ORIGINAL LineCoverFinal -/
/- BEGIN ORIGINAL GenericNoQuadricProduct -/
/-! Final conductor-facing generic open. The same concrete nonzero
polynomial works before arbitrary nonzero reciprocal normalization,
and therefore can be intersected with all other finite polynomial
open conditions without choosing a separate evaluation direction. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem generic_mask_square_six_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21) :
    ∃ p:SourceRing K,p≠0 ∧
      ∀ eta:Fin 3→K,MvPolynomial.eval eta p≠0→
        Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6 ∧
        ∀ s:I→K,(∀ i,s i≠0)→
        Module.finrank K (productSpan ((T.rescaleU s).maskSpace eta) ((T.rescaleU s).maskSpace eta))=6 := by
  obtain ⟨p,hp,hopen⟩:=generic_no_quadric_open h hI
  refine ⟨p,hp,fun eta he=>?_⟩
  exact ⟨no_quadric_productSpan_six T eta (hopen eta he),
    fun s hs=>no_quadric_rescaleU_productSpan_six T eta s hs (hopen eta he)⟩

theorem generic_no_smooth_gauge_open
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21) :
    ∃ p:SourceRing K,p≠0 ∧
      ∀ eta:Fin 3→K,MvPolynomial.eval eta p≠0→
        ∀ s:I→K,(∀ i,s i≠0)→
        ∀ A:(Fin 3→K)≃ₗ[K](Fin 3→K),
          ∃ i,(A.symm (((T.rescaleU s).U i).mulVec eta)) 0*
              (A.symm (((T.rescaleU s).U i).mulVec eta)) 2-
              (A.symm (((T.rescaleU s).U i).mulVec eta) 1)^2≠0 := by
  obtain ⟨p,hp,hopen⟩:=generic_no_quadric_open h hI
  refine ⟨p,hp,fun eta he s hs A=>?_⟩
  exact no_quadric_no_smooth_gauge (T.rescaleU s) eta
    (no_quadric_rescaleU T eta s hs (hopen eta he)) A

#print axioms generic_mask_square_six_open
#print axioms generic_no_smooth_gauge_open
end M3NoConic
/- END ORIGINAL GenericNoQuadricProduct -/
