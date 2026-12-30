import CNoConicProof04
import CNoConicProof05
import CNoConicProof01
import CNoConicProof02
import CNoConicProof03
import GraphProjectionExtension

/- BEGIN ORIGINAL MixedStationaryTerminal -/
/-! Mixed-normal terminal: four independent rank-one tests with
identical small-label coefficients and disjoint exterior fibres.
For each output group choose the three independent other tests.
Their projected native action agrees, so the common-composition
rank-one lemma makes the corresponding output rowplane map zero.
Summing the stationary projectors contradicts a nonzero rowpoint. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem mixed_group_projected_native_equal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (t:{i//i∈J}→K)
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (l m n:K) (hlm:l≠m) (hln:l≠n)
    (hP:∀ i:{i//i∈J},t i≠l→P (T.W i.val)=0)
    (A A':Matrix (Fin 3) (Fin 3) K)
    (hA:∀ i:{i//i∈J},t i≠m→T.alpha A i.val=0)
    (hA':∀ i:{i//i∈J},t i≠n→T.alpha A' i.val=0)
    (hsmall:∀ i∉J,T.alpha A i=T.alpha A' i)
    (B:Matrix (Fin 3) (Fin 3) K) :
    P (B*A)=P (B*A') := by
  have hh:=congrArg P (h.mul_eq A B)
  have hh':=congrArg P (h.mul_eq A' B)
  rw [← hh,← hh',map_sum,map_sum]
  simp_rw [map_smul]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hJ:i∈J
  · let j:{i//i∈J}:=⟨i,hJ⟩
    by_cases ht:t j=l
    · have htm:t j≠m:=ht ▸ hlm
      have htn:t j≠n:=ht ▸ hln
      rw [hA j htm,hA' j htn]
    · rw [hP j ht,smul_zero,smul_zero]
  · rw [hsmall i hJ]

/-! Choose three of four independent axes outside an arbitrary
projector fibre. This finite step is kept separate from native matrices. -/
theorem three_axes_avoiding_value (l:Fin 4→K) (hl:Function.Injective l) (m:K) :
    ∃ k:Fin 3→Fin 4,Function.Injective k ∧ ∀ i,l (k i)≠m := by
  classical
  let L:=Finset.univ.filter (fun i:Fin 4=>l i≠m)
  have hL:3≤L.card := by
    have hsmallcount:(Finset.univ.filter (fun i:Fin 4=>l i=m)).card≤1 := by
      apply Finset.card_le_one.mpr
      intro i hi k hk
      exact hl ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
    have hh:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ:Finset (Fin 4))) (p:=fun i=>l i=m)
    simp only [Finset.card_univ,Fintype.card_fin] at hh
    change (Finset.univ.filter (fun i:Fin 4=>l i=m)).card+L.card=4 at hh
    omega
  obtain ⟨E,hEL,hE⟩:=Finset.exists_subset_card_eq hL
  have hc:Fintype.card {i//i∈E}=3:=by rw [Fintype.card_coe,hE]
  let e:Fin 3≃{i//i∈E}:=(Fintype.equivFinOfCardEq hc).symm
  let k:Fin 3→Fin 4:=fun i=>(e i).val
  have hk:Function.Injective k:=fun i j he=>e.injective (Subtype.ext he)
  exact ⟨k,hk,fun i=>(Finset.mem_filter.mp (hEL (e i).property)).2⟩

/-! The projected response is a linear map on the literal physical
rowplane. Its domain is the subtype R itself; no existential full-bank
map or nested subtype composition is needed. -/
def physicalProjectedRowplane
    (R:Submodule K (Fin 3→K))
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (s:Fin 3→K) : R→ₗ[K] Matrix (Fin 3) (Fin 3) K where
  toFun a:=P (Matrix.vecMulVec s a.val)
  map_add' a b := by
    change P (Matrix.vecMulVec s (a.val+b.val))=P (Matrix.vecMulVec s a.val)+P (Matrix.vecMulVec s b.val)
    rw [← map_add]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply,mul_add]
  map_smul' c a := by
    change P (Matrix.vecMulVec s (c • a.val))=c • P (Matrix.vecMulVec s a.val)
    rw [← map_smul]
    congr 1
    ext i j
    simp [Matrix.vecMulVec_apply,mul_left_comm,mul_comm,mul_assoc]

abbrev AxisCoordinateSource (H R:Submodule K (Fin 3→K)) := ↥(doubleBank H R)
abbrev AxisCoordinateTarget (R:Submodule K (Fin 3→K)) := ((Fin 2→K)→ₗ[K] R)

def threeAxisCoords (H R:Submodule K (Fin 3→K)) (x y:Fin 3→K)
    (A:Fin 3→doubleBank H R) : Fin 3→((Fin 2→K)→ₗ[K] R) :=
  fun i=>doubleBankMap H R x y (A i)

set_option maxHeartbeats 500000 in
theorem threeAxisCoords_independent
    (H R:Submodule K (Fin 3→K)) (u v x y:Fin 3→K)
    (hH:H=Submodule.span K ({u,v}:Set (Fin 3→K)))
    (hx₀:dotProduct x u=1) (hx₁:dotProduct x v=0)
    (hy₀:dotProduct y u=0) (hy₁:dotProduct y v=1)
    (A:Fin 3→doubleBank H R) (hli:LinearIndependent K A) :
    LinearIndependent K (threeAxisCoords H R x y A) := by
  let D:AxisCoordinateSource H R→ₗ[K] AxisCoordinateTarget R:=doubleBankMap H R x y
  have hinj:Function.Injective D:=doubleBankMap_injective H R u v x y hH hx₀ hx₁ hy₀ hy₁
  have hEq:∀ i:Fin 3,D (A i)=threeAxisCoords H R x y A i:=fun _=>rfl
  exact @injective_linearMap_preserves_LI_eq K (AxisCoordinateSource H R) (AxisCoordinateTarget R) (Fin 3)
    (inferInstanceAs (Field K))
    (inferInstanceAs (AddCommGroup (AxisCoordinateSource H R)))
    (inferInstanceAs (Module K (AxisCoordinateSource H R)))
    (inferInstanceAs (AddCommGroup (AxisCoordinateTarget R)))
    (inferInstanceAs (Module K (AxisCoordinateTarget R)))
    D hinj A (threeAxisCoords H R x y A) hEq hli


theorem threeAxisCoords_rank
    (H R:Submodule K (Fin 3→K)) (x y:Fin 3→K)
    (A:Fin 3→doubleBank H R)
    (hrank:∀ i,Module.finrank K (A i).val.transpose.mulVecLin.range≤1) :
    ∀ i,Module.finrank K (threeAxisCoords H R x y A i).range≤1 := by
  intro i
  change Module.finrank K (doubleBankMap H R x y (A i)).range≤1
  exact (doubleBankMap_rank_le H R x y (A i)).trans (hrank i)

/-! Projected action of physical probes becomes equality of the
corresponding coordinate-map compositions. -/
theorem threeAxisCoords_common_action
    (H R:Submodule K (Fin 3→K)) (x y s:Fin 3→K)
    (A:Fin 3→doubleBank H R)
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hsame:∀ i,∀ C:Matrix (Fin 3) (Fin 3) K,P (C*(A i).val)=P (C*(A 0).val)) :
    ∀ i,(physicalProjectedRowplane R P s).comp (threeAxisCoords H R x y A i)=
      (physicalProjectedRowplane R P s).comp (threeAxisCoords H R x y A 0) := by
  intro i
  apply LinearMap.ext
  intro z
  change P (Matrix.vecMulVec s ((doubleBankMap H R x y (A i)) z).val)=
    P (Matrix.vecMulVec s ((doubleBankMap H R x y (A 0)) z).val)
  simp only [doubleBankMap_val]
  have hh:=hsame i (Matrix.vecMulVec s (z 0 • x+z 1 • y))
  simpa only [Matrix.vecMulVec_mul,rowApply,LinearMap.coe_mk,AddHom.coe_mk] using hh

/-! Use the generic actual rank-one lemma before specializing to a
submodule carrying the physical rowplane; this keeps the response
application independent of the double-bank dependent types. -/
theorem three_rank_one_response_zero {Y:Type*}
    [AddCommGroup Y] [Module K Y] [Module.Finite K Y]
    (hY:Module.finrank K Y=2)
    (B:Fin 3→((Fin 2→K)→ₗ[K] Y))
    (F:Y→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hli:LinearIndependent K B) (hB:∀ i,Module.finrank K (B i).range≤1)
    (hcomp:∀ i,F.comp (B i)=F.comp (B 0)) : ∀ a:Y,F a=0 := by
  have hX:Module.finrank K (Fin 2→K)=2:=by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hF:F=0:=rank_one_common_composite_zero (K:=K) (X:=Fin 2→K) (Y:=Y)
    (Z:=Matrix (Fin 3) (Fin 3) K) B F hX hY hli hB hcomp
  intro a
  rw [hF,LinearMap.zero_apply]

/-! Exact physical conclusion: if three independent rank-one tests
have the same projected native action, the projector vanishes on the
entire rowplane. Every intermediate type is explicit. -/
theorem three_axes_projected_rowplane_zero
    (H R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2)
    (u v x y:Fin 3→K) (hH:H=Submodule.span K ({u,v}:Set (Fin 3→K)))
    (hx₀:dotProduct x u=1) (hx₁:dotProduct x v=0)
    (hy₀:dotProduct y u=0) (hy₁:dotProduct y v=1)
    (A:Fin 3→doubleBank H R) (hli:LinearIndependent K A)
    (hrank:∀ i,Module.finrank K (A i).val.transpose.mulVecLin.range≤1)
    (P:Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (s:Fin 3→K)
    (hsame:∀ i,∀ C:Matrix (Fin 3) (Fin 3) K,P (C*(A i).val)=P (C*(A 0).val)) :
    ∀ a∈R,P (Matrix.vecMulVec s a)=0 := by
  have hliB:LinearIndependent K (threeAxisCoords H R x y A):=
    threeAxisCoords_independent H R u v x y hH hx₀ hx₁ hy₀ hy₁ A hli
  have hB:∀ i,Module.finrank K (threeAxisCoords H R x y A i).range≤1:=
    threeAxisCoords_rank H R x y A hrank
  have hcomp:∀ i,(physicalProjectedRowplane R P s).comp (threeAxisCoords H R x y A i)=
      (physicalProjectedRowplane R P s).comp (threeAxisCoords H R x y A 0):=
    threeAxisCoords_common_action H R x y s A P hsame
  have hzero:∀ a:R,physicalProjectedRowplane R P s a=0:=
    three_rank_one_response_zero (Y:=R) hR (threeAxisCoords H R x y A)
      (physicalProjectedRowplane R P s) hliB hB hcomp
  intro a ha
  exact hzero ⟨a,ha⟩

set_option maxHeartbeats 500000 in
theorem four_axes_mixed_stationary_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (t:{i//i∈J}→K)
    (H R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2)
    (u v x y:Fin 3→K) (hH:H=Submodule.span K ({u,v}:Set (Fin 3→K)))
    (hx₀:dotProduct x u=1) (hx₁:dotProduct x v=0)
    (hy₀:dotProduct y u=0) (hy₁:dotProduct y v=1)
    (l:Fin 4→K) (hl:Function.Injective l)
    (A:Fin 4→doubleBank H R) (hli:LinearIndependent K A)
    (hrank:∀ i,Module.finrank K (A i).val.transpose.mulVecLin.range≤1)
    (hbig:∀ i j,t j≠l i→T.alpha (A i).val j.val=0)
    (hsmall:∀ i k,∀ j∉J,T.alpha (A i).val j=T.alpha (A k).val j)
    (P:K→Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K)
    (hP:∀ m j,t j≠m→P m (T.W j.val)=0)
    (hPsum:∀ M,∑ m∈Finset.univ.image t,P m M=M)
    (s:Fin 3→K) (hs:s≠0) :
    False := by
  classical
  have hzero:∀ m,∀ a∈R,P m (Matrix.vecMulVec s a)=0 := by
    intro m
    obtain ⟨k,hk,havoid⟩:=three_axes_avoiding_value l hl m
    let A₀:Fin 3→doubleBank H R:=A ∘ k
    have hli₀:LinearIndependent K A₀:=hli.comp k hk
    have hrank₀:∀ i,Module.finrank K (A₀ i).val.transpose.mulVecLin.range≤1 := fun i=>hrank (k i)
    have hsame:∀ i,∀ C:Matrix (Fin 3) (Fin 3) K,P m (C*(A₀ i).val)=P m (C*(A₀ 0).val) := by
      intro i C
      exact mixed_group_projected_native_equal h J t (P m) m (l (k i)) (l (k 0))
        (Ne.symm (havoid i)) (Ne.symm (havoid 0)) (hP m) (A (k i)).val (A (k 0)).val
        (hbig (k i)) (hbig (k 0)) (hsmall (k i) (k 0)) C
    exact three_axes_projected_rowplane_zero H R hR u v x y hH hx₀ hx₁ hy₀ hy₁
      A₀ hli₀ hrank₀ (P m) s hsame
  have hRne:R≠⊥:=by intro he; rw [he,finrank_bot] at hR; omega
  obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hRne
  have hh:=hPsum (Matrix.vecMulVec s a)
  simp_rw [hzero _ a ha] at hh
  simp at hh
  exact Matrix.vecMulVec_ne_zero hs ha0 hh.symm

#print axioms mixed_group_projected_native_equal
#print axioms three_axes_avoiding_value
#print axioms physicalProjectedRowplane
#print axioms threeAxisCoords_independent
#print axioms threeAxisCoords_rank
#print axioms threeAxisCoords_common_action
#print axioms three_rank_one_response_zero
#print axioms three_axes_projected_rowplane_zero
#print axioms four_axes_mixed_stationary_impossible
end M3NoConic
/- END ORIGINAL MixedStationaryTerminal -/
/- BEGIN ORIGINAL EightStationaryFrame -/
/-! Assemble the full stationary frame from exact physical
eight-label support, fixed small output rowpoint, and a complementary
physical top double bank. This is shared by the fixed and moving
second normal terminal proofs. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

structure EightStationaryFrame
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (H R:Submodule K (Fin 3→K)) where
  t:{i//i∈J}→K
  A:K→doubleBank H R→ₗ[K] doubleBank H R
  P:K→Matrix (Fin 3) (Fin 3) K→ₗ[K] Matrix (Fin 3) (Fin 3) K
  alpha_inj:Function.Injective (thinTopAlpha T J H R)
  source_sum_rank:∑ l:{l//l∈Finset.univ.image t},Module.finrank K (A l.val).range=4
  source_coeff:∀ l z,thinTopAlpha T J H R (A l z)=fibreLin t l (thinTopAlpha T J H R z)
  output_sum:∀ M,∑ l∈Finset.univ.image t,P l M=M
  output_literal:∀ l i,P l (T.W i.val)=if t i=l then T.W i.val else 0
  output_row_rank:∀ l∈Finset.univ.image t,∀ a:Fin 3→K,
    Module.finrank K ((rowOnlyBank (P:=Fin 3) (K∙a)).map (P l))≤1
  group_rank:∀ l∈Finset.univ.image t,
    Module.finrank K (activeU T.rotate.rotate (groupLabels J t l))≤3

theorem exists_eight_stationary_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (G:Finset I) (h8:G.card=8)
    (p r:Fin 3→K) (hp:p≠0) (hr:r≠0)
    (H R:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2) (hR:Module.finrank K R=2)
    (hHker:H=(dotLin r).ker) (hRdisj:(K∙p)⊓R=⊥)
    (hsmall:Module.finrank K (activeU T.rotate.rotate G)=5)
    (hpoint:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G)
    (hplane:∀ i∈G,T.V i∈columnBank H) :
    Nonempty (EightStationaryFrame T (Finset.univ\G) H R) := by
  classical
  let J:=Finset.univ\G
  have hz:∀ i∈G,wRow T.rotate.rotate r i=0 := by
    intro i hi
    apply (wRow_eq_zero_iff T.rotate.rotate r i).mpr
    rw [← hHker]
    exact hplane i hi
  have hn:∀ i∉G,wRow T.rotate.rotate r i≠0 := by
    intro i hi he
    have hh:T.V i∈columnBank H := by rw [hHker]; exact (wRow_eq_zero_iff T.rotate.rotate r i).mp he
    have hc:=exact_plane_capacity8 h.rotate (by omega) H hH (insert i G) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hh
      · exact hplane j hj)
    rw [Finset.card_insert_of_notMem hi,h8] at hc
    omega
  obtain ⟨hα,he,hα4⟩:=thinTopAlpha_range h hI G h8 p r hp hr H R hH hR hHker hRdisj hsmall hpoint hz hn
  have hJ8:(Finset.univ\J).card=8 := by
    have he':Finset.univ\J=G:=by ext i; simp [J]
    rw [he',h8]
  obtain ⟨s,s',t,P,ht,hs,hclosed,hPsum,hPw,hfactor⟩:=plane8_full_output_projectors
    h.rotate.rotate hI J r hr hJ8 (fun i hi=>hz i (by simpa [J] using hi))
    (fun i hi=>hn i (Finset.mem_sdiff.mp hi).2)
  have hclosed':∀ l w,w∈(thinTopAlpha T J H R).range→fibreLin t l w∈(thinTopAlpha T J H R).range := by
    intro l w hw
    rw [he] at hw ⊢
    exact hclosed l w hw
  obtain ⟨A,hA,hAsum,hAdim⟩:=stationary_source_fibres (thinTopAlpha T J H R) hα t hclosed'
  have hA4:(∑ l:{l//l∈Finset.univ.image t},Module.finrank K (A l.val).range)=4 := by
    rw [← hAdim,doubleBank_finrank_two_left H R hH,hR]
  have hPlit:∀ l i,P l (T.W i.val)=if t i=l then T.W i.val else 0 :=
    stationary_literal_projector T.rotate.rotate J t P hPw
  have hPbound:∀ l∈Finset.univ.image t,
      Module.finrank K (P l).range≤3 ∧ ∀ a:Fin 3→K,Module.finrank K ((rowOnlyBank (P:=Fin 3) (K∙a)).map (P l))≤1 := by
    intro l hl
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hl
    exact ⟨stationary_full_projection_rank (P (t j)) s _ (hs j) (hfactor j),
      fun a=>stationary_row_point_projection_rank (P (t j)) s _ a (hs j) (hfactor j)⟩
  refine ⟨⟨t,A,P,hα,hA4,hA,hPsum,hPlit,fun l hl=>(hPbound l hl).2,?_⟩⟩
  intro l hl
  exact stationary_fibre_activeU_rank T.rotate.rotate J t P hPw l (hPbound l hl).1

theorem eight_fixed_stationary_exclusion
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (J:Finset I) (H R:Submodule K (Fin 3→K)) (hH:Module.finrank K H=2)
    (D:EightStationaryFrame T J H R) (b:Fin 3→K) (hb:b≠0) (hbR:b∈R)
    (hsmall:∀ a∈H,∀ i∉J,T.alpha (Matrix.vecMulVec a b) i=0) :
    False := by
  exact fixed_second_physical_stationary h J D.t H R hH b hb hbR hsmall D.A D.P
    D.source_sum_rank D.source_coeff (fun l i hi=>by rw [D.output_literal,if_neg hi])
    D.output_sum (fun l hl=>D.output_row_rank l hl b)

#print axioms exists_eight_stationary_frame
#print axioms eight_fixed_stationary_exclusion
end M3NoConic
/- END ORIGINAL EightStationaryFrame -/
/- BEGIN ORIGINAL EightMixedExclusion -/
/-! Close the moving second-normal case given its one skew functional:
the kernel of that functional kills every small label. The actual
stationary frame turns the local rank-one group budget into four
normalized independent tests, and the native mixed terminal applies. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem eight_mixed_stationary_exclusion
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (p:Fin 3→K) (hp:p≠0)
    (H R:Submodule K (Fin 3→K)) (hR:Module.finrank K R=2)
    (hRdisj:(K∙p)⊓R=⊥)
    (hsmall:Module.finrank K (activeU T.rotate.rotate G)=5)
    (hpoint:rowOnlyBank (K∙p)≤activeU T.rotate.rotate G)
    (u v:Fin 3→K) (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hH:H=Submodule.span K ({u,v}:Set (Fin 3→K)))
    (D:EightStationaryFrame T (Finset.univ\G) H R)
    (σ:doubleBank H R→ₗ[K] K)
    (hσsmall:∀ C:doubleBank H R,σ C=0→∀ i∈G,T.alpha C.val i=0) :
    False := by
  classical
  let J:=Finset.univ\G
  let f:=thinTopAlpha T J H R
  let E:=doubleBank H R
  have hσ:∀ l∈Finset.univ.image D.t,∀ C:E,C∈(D.A l).range→σ C=0→C=0 := by
    intro l hl C hC hσ
    obtain ⟨B,rfl⟩:=hC
    apply Subtype.ext
    have hc:∀ i∉groupLabels J D.t l,T.alpha (D.A l B).val i=0 := by
      intro i hi
      by_cases hJ:i∈J
      · let j:{i//i∈J}:=⟨i,hJ⟩
        have ht:D.t j≠l:=fun ht=>hi ((groupLabels_mem_iff J D.t l j).mpr ht)
        have hh:=congrFun (D.source_coeff l B) j
        simp [fibreLin,fibrePart,ht] at hh
        exact hh
      · exact hσsmall (D.A l B) hσ i (by simpa [J] using hJ)
    have hP:∀ i∈groupLabels J D.t l,D.P l (T.W i)=T.W i := by
      intro i hi
      obtain ⟨j,rfl,hj⟩:=(mem_groupLabels J D.t l i).mp hi
      rw [D.output_literal,if_pos hj]
    exact stationary_group_no_nonzero_test h (groupLabels J D.t l) (D.P l) hP
      (D.output_row_rank l hl) (D.A l B).val hc
  obtain ⟨l,C,hl,hlmem,hli,hC,hσC,hsupport⟩:=normalized_four_stationary_axes f D.alpha_inj D.t D.A
    D.source_coeff D.source_sum_rank σ hσ
  have hrank:∀ k,Module.finrank K (C k).val.transpose.mulVecLin.range≤1 := by
    intro k
    apply stationary_top_literal_rank_one h G (groupLabels J D.t (l k)) (by omega)
      (D.group_rank (l k) (hlmem k)) p hp hpoint H R hRdisj (C k).val (C k).property
    intro i hi
    have hiG:i∉G:=fun hn=>hi (Finset.mem_union_left _ hn)
    let j:{i//i∈J}:=⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hiG⟩⟩
    have ht:D.t j≠l k:=fun he=>hi (Finset.mem_union_right _ ((groupLabels_mem_iff J D.t (l k) j).mpr he))
    exact hsupport k j ht
  have hsame:∀ k j,∀ i∉J,T.alpha (C k).val i=T.alpha (C j).val i := by
    intro k j i hi
    have he:σ (C k-C j)=0:=by rw [map_sub,hσC k,hσC j,sub_self]
    have hh:=hσsmall (C k-C j) he i (by simpa [J] using hi)
    change T.alphaLin ((C k).val-(C j).val) i=0 at hh
    rw [map_sub,Pi.sub_apply] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨x,y,hx₀,hx₁,hy₀,hy₁⟩:=dual_pair u v huv
  exact four_axes_mixed_stationary_impossible h J D.t H R hR u v x y hH hx₀ hx₁ hy₀ hy₁ l hl C hli hrank
    hsupport hsame D.P (fun m j hj=>by rw [D.output_literal,if_neg hj]) D.output_sum
    (Pi.single (0:Fin 3) 1) (by intro hz; have he:=congrFun hz 0; simp at he)

#print axioms eight_mixed_stationary_exclusion
end M3NoConic
/- END ORIGINAL EightMixedExclusion -/
/- BEGIN ORIGINAL LowNormalRankTwo -/
/-! A rank-two scalar shadow on a two-dimensional source line
necessarily comes from a constant projective normal. If the normal
itself had dimension two, the two distinct scaled copies would fill
the same two-dimensional shadow and force a non-ground scalar to
stabilize a finite K-space. -/
open scoped BigOperators
namespace M3NoConic
variable {K L:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem rank_two_normal_fixed
    (eta f:Fin 3→L) (hf:f≠0) (i j:Fin 3)
    (hi:eta i≠0) (hj:eta j∉K∙(eta i))
    (hshadow:Module.finrank K (normalEvaluation (K:=K) eta f).range≤2) :
    ∃ g:L,g≠0 ∧ ∀ l,f l∈K∙g := by
  classical
  let X:=Submodule.span K (Set.range f)
  let Y:=(normalEvaluation (K:=K) eta f).range
  change Module.finrank K Y≤2 at hshadow
  letI : Module.Finite K X:=Module.Finite.span_of_finite K (Set.finite_range f)
  let A:=X.map (extScale (K:=K) (eta i))
  let B:=X.map (extScale (K:=K) (eta j))
  have hj0:eta j≠0 := by intro hz; exact hj (by rw [hz]; exact Submodule.zero_mem _)
  have ha:Module.finrank K A=Module.finrank K X:=
    (Submodule.equivMapOfInjective _ (extScale_injective (K:=K) (eta i) hi) X).finrank_eq.symm
  have hb:Module.finrank K B=Module.finrank K X:=
    (Submodule.equivMapOfInjective _ (extScale_injective (K:=K) (eta j) hj0) X).finrank_eq.symm
  have hAY:A≤Y:=normalEvaluation_scaled_span (K:=K) eta f i
  have hBY:B≤Y:=normalEvaluation_scaled_span (K:=K) eta f j
  have hXmax:=Submodule.finrank_mono hAY
  rw [ha] at hXmax
  by_cases hdim:Module.finrank K X=2
  · have hA:Y=A := (Submodule.eq_of_le_of_finrank_le hAY (by rw [ha,hdim]; exact hshadow)).symm
    have hB:Y=B := (Submodule.eq_of_le_of_finrank_le hBY (by rw [hb,hdim]; exact hshadow)).symm
    have he:A=B:=hA.symm.trans hB
    have hxneq:=scaled_subspaces_ne X (by omega) (eta i) (eta j) hi hj0 hj
    exact False.elim (hxneq he)
  · obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hf
    have hle:K∙(f k)≤X := (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨k,rfl⟩)
    have hlow:=Submodule.finrank_mono hle
    rw [finrank_span_singleton hk] at hlow
    have hd:Module.finrank K X=1 := by omega
    have he:K∙(f k)=X:=Submodule.eq_of_le_of_finrank_le hle (by rw [finrank_span_singleton hk,hd])
    exact ⟨f k,hk,fun l=>he.symm ▸ (Submodule.subset_span ⟨l,rfl⟩ : f l∈X)⟩

#print axioms rank_two_normal_fixed
end M3NoConic
/- END ORIGINAL LowNormalRankTwo -/
/- BEGIN ORIGINAL SecondNormalGeometry -/
/-! Classify the minority component on the same physical source line
using actual low scalar-shadow bounds, with explicit complementary row
plane in both cases. The mixed plane's symmetric three-test kernel
leaves precisely one scalar coefficient for all eight small labels. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
variable [Fintype I] [DecidableEq I] [DecidableEq K]

theorem alpha_all_zero_matrix_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (A:Matrix (Fin 3) (Fin 3) K) (hA:∀ i,T.alpha A i=0) :
    A=0 := by
  have hh:=h.mul_eq A (1:Matrix (Fin 3) (Fin 3) K)
  simp_rw [hA,zero_mul,zero_smul] at hh
  simpa using hh.symm

theorem alpha_line_coefficients_span
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (u v b:Fin 3→K) (i:I)
    (hu:T.alpha (Matrix.vecMulVec u b) i=0) (hv:T.alpha (Matrix.vecMulVec v b) i=0) :
    ∀ a∈Submodule.span K ({u,v}:Set (Fin 3→K)),T.alpha (Matrix.vecMulVec a b) i=0 := by
  intro a ha
  obtain ⟨c,d,hcd⟩:=Submodule.mem_span_pair.mp ha
  have he:Matrix.vecMulVec a b=c • Matrix.vecMulVec u b+d • Matrix.vecMulVec v b := by
    rw [← hcd]
    ext q p
    simp [Matrix.vecMulVec_apply,add_mul,mul_assoc]
  rw [he]
  change T.alphaLin (_+_) i=0
  rw [map_add,Pi.add_apply,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
  change c • T.alpha (Matrix.vecMulVec u b) i+d • T.alpha (Matrix.vecMulVec v b) i=0
  rw [hu,hv,smul_zero,smul_zero,add_zero]

theorem constant_normals_independent
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (u p b:Fin 3→K) (hu:u≠0) (hp:p≠0) (hb:b≠0)
    (hpzero:∀ i∉G,T.alpha (Matrix.vecMulVec u p) i=0)
    (hbzero:∀ i∈G,T.alpha (Matrix.vecMulVec u b) i=0) :
    b∉K∙p := by
  intro hm
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hm
  have hc:c≠0:=by intro hz; exact hb (by rw [hz,zero_smul])
  have hall:∀ i,T.alpha (Matrix.vecMulVec u p) i=0 := by
    intro i
    by_cases hi:i∈G
    · have hh:=hbzero i hi
      have he:Matrix.vecMulVec u (c • p)=c • Matrix.vecMulVec u p := by
        ext q j; simp [Matrix.vecMulVec_apply,mul_left_comm]
      rw [he] at hh
      change T.alphaLin (c • Matrix.vecMulVec u p) i=0 at hh
      rw [map_smul,Pi.smul_apply,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hc
    · exact hpzero i hi
  exact Matrix.vecMulVec_ne_zero hu hp (alpha_all_zero_matrix_zero h _ hall)

theorem complementary_rowplane_from_independent
    (p b:Fin 3→K) (hp:p≠0) (hb:b≠0) (hbp:b∉K∙p) :
    ∃ R:Submodule K (Fin 3→K),Module.finrank K R=2 ∧ b∈R ∧ (K∙p)⊓R=⊥ := by
  have hli:LinearIndependent K (![p,b]:Fin 2→Fin 3→K) := by
    apply linearIndependent_fin2.mpr
    refine ⟨hb,?_⟩
    intro c he
    change c • b=p at he
    have hc:c≠0:=by intro hz; rw [hz,zero_smul] at he; exact hp he.symm
    apply hbp
    refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
    rw [← he,smul_smul,inv_mul_cancel₀ hc,one_smul]
  obtain ⟨x,y,hx₀,hx₁,hy₀,hy₁⟩:=dual_pair p b hli
  let R:=(dotLin x).ker
  have hx:x≠0:=by intro hz; rw [hz,zero_dotProduct] at hx₀; exact zero_ne_one hx₀
  have hdim:=nonzeroForm_ker_finrank (dotLin x) (fun he=>hx (dotLin_injective (by simpa using he)))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  change Module.finrank K R+1=3 at hdim
  refine ⟨R,by omega,LinearMap.mem_ker.mpr hx₁,?_⟩
  apply bot_unique
  intro a ha
  obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp ha.1
  have he:=LinearMap.mem_ker.mp ha.2
  rw [map_smul] at he
  change c • dotProduct x p=0 at he
  rw [hx₀,smul_eq_mul,mul_one] at he
  rw [he,zero_smul]
  exact Submodule.zero_mem _

theorem mixed_normal_avoids_fixed_normal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (u v p a b:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K)) (hp:p≠0)
    (hfixed:∀ i∉G,T.alpha (Matrix.vecMulVec u p) i=0 ∧ T.alpha (Matrix.vecMulVec v p) i=0)
    (hmixed:∀ i∈G,∀ k,T.alpha (symTests u v a b k) i=0) :
    p∉Submodule.span K ({a,b}:Set (Fin 3→K)) := by
  intro hm
  obtain ⟨c,d,hp'⟩:=Submodule.mem_span_pair.mp hm
  have hcd:![c,d]≠(0:Fin 2→K) := by
    intro he
    have hc:=congrFun he 0
    have hd:=congrFun he 1
    change c=0 at hc
    change d=0 at hd
    exact hp (by rw [← hp',hc,hd,zero_smul,zero_smul,add_zero])
  have hw:c • u+d • v≠0 := by
    intro hz
    have hh := (Fintype.linearIndependent_iff.mp huv) (![c,d]:Fin 2→K)
      (by simpa [Fin.sum_univ_two] using hz)
    exact hcd (funext hh)
  let C:=Matrix.vecMulVec (c • u+d • v) p
  have he:C=c^2 • symTests u v a b 0+(c*d) • symTests u v a b 1+d^2 • symTests u v a b 2 := by
    unfold C
    rw [← hp']
    ext q j
    simp [symTests,Matrix.vecMulVec_apply,add_mul,mul_add]
    ring
  have hall:∀ i,T.alpha C i=0 := by
    intro i
    by_cases hi:i∈G
    · rw [he]
      change T.alphaLin (_+_) i=0
      rw [map_add,map_add,Pi.add_apply,Pi.add_apply,map_smul,map_smul,map_smul,
        Pi.smul_apply,Pi.smul_apply,Pi.smul_apply]
      change c^2 • T.alpha (symTests u v a b 0) i+(c*d) • T.alpha (symTests u v a b 1) i+
        d^2 • T.alpha (symTests u v a b 2) i=0
      simp [hmixed i hi]
    · exact alpha_line_coefficients_span T u v p i (hfixed i hi).1 (hfixed i hi).2 _
        (Submodule.mem_span_pair.mpr ⟨c,d,rfl⟩)
  exact Matrix.vecMulVec_ne_zero hw hp (alpha_all_zero_matrix_zero h C hall)

theorem mixed_skew_functional
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (H R:Submodule K (Fin 3→K))
    (u v a b:Fin 3→K)
    (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hab:LinearIndependent K (![a,b]:Fin 2→Fin 3→K))
    (hH:H=Submodule.span K ({u,v}:Set (Fin 3→K)))
    (hR:R=Submodule.span K ({a,b}:Set (Fin 3→K)))
    (hmixed:∀ i∈G,∀ k,T.alpha (symTests u v a b k) i=0) :
    ∃ σ:doubleBank H R→ₗ[K] K,
      ∀ C:doubleBank H R,σ C=0→∀ i∈G,T.alpha C.val i=0 := by
  classical
  have hHu:u∈H:=by rw [hH]; exact Submodule.subset_span (by simp)
  have hHv:v∈H:=by rw [hH]; exact Submodule.subset_span (by simp)
  have hRa:a∈R:=by rw [hR]; exact Submodule.subset_span (by simp)
  have hRb:b∈R:=by rw [hR]; exact Submodule.subset_span (by simp)
  have htest:∀ k,symTests u v a b k∈doubleBank H R := by
    intro k
    fin_cases k
    · exact outer_mem_doubleBank hHu hRa
    · exact Submodule.add_mem _ (outer_mem_doubleBank hHv hRa) (outer_mem_doubleBank hHu hRb)
    · exact outer_mem_doubleBank hHv hRb
  let E:=doubleBank H R
  let W:Fin 3→E:=fun k=>⟨symTests u v a b k,htest k⟩
  let S:=Submodule.span K (Set.range W)
  have hli:LinearIndependent K W := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have he:=congrArg E.subtype hc
    rw [map_sum,map_zero] at he
    simp_rw [map_smul] at he
    exact (Fintype.linearIndependent_iff.mp (symTests_independent u v a b huv hab)) c he
  have hS:Module.finrank K S=3 := by unfold S; rw [finrank_span_eq_card hli,Fintype.card_fin]
  have hH2:Module.finrank K H=2 := by
    have hh:Set.range (![u,v]:Fin 2→Fin 3→K)={u,v}:=by ext z; simp [or_comm]
    rw [hH,← hh,finrank_span_eq_card huv,Fintype.card_fin]
  have hR2:Module.finrank K R=2 := by
    have hh:Set.range (![a,b]:Fin 2→Fin 3→K)={a,b}:=by ext z; simp [or_comm]
    rw [hR,← hh,finrank_span_eq_card hab,Fintype.card_fin]
  have hE:Module.finrank K E=4:=by unfold E; rw [doubleBank_finrank_two_left H R hH2,hR2]
  have hproper:S<⊤:=lt_of_le_of_ne le_top (fun he=>by rw [he,finrank_top,hE] at hS; omega)
  obtain ⟨z,_,hz⟩:=exists_mem_notMem_of_lt hproper
  obtain ⟨σ,hσ,hSker⟩:=Submodule.exists_le_ker_of_notMem hz
  have hσ0:σ≠0:=fun he=>hσ (by rw [he]; rfl)
  have hkd:=nonzeroForm_ker_finrank σ hσ0
  have he:S=σ.ker:=Submodule.eq_of_le_of_finrank_le hSker (by omega)
  refine ⟨σ,?_⟩
  intro C hC i hi
  have hmem:C∈S:=he.symm ▸ (LinearMap.mem_ker.mpr hC)
  let F:E→ₗ[K] K:=(LinearMap.proj i).comp (T.alphaLin.comp E.subtype)
  have hF:S≤F.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨k,rfl⟩
    exact LinearMap.mem_ker.mpr (hmixed i hi k)
  exact LinearMap.mem_ker.mp (hF hmem)

#print axioms alpha_all_zero_matrix_zero
#print axioms alpha_line_coefficients_span
#print axioms constant_normals_independent
#print axioms complementary_rowplane_from_independent
#print axioms mixed_normal_avoids_fixed_normal
#print axioms mixed_skew_functional
end M3NoConic
/- END ORIGINAL SecondNormalGeometry -/
/- BEGIN ORIGINAL LineThinReduction -/

/-! A constant normal component on a physical source line produces
an exact effective thin family in the reversed tape. The complement
of the constant component is not an arbitrary extra set: its every
literal test coefficient is nonzero as a functional on that thin
family. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [DecidableEq L]
variable [Fintype I] [DecidableEq I]

theorem thinFamily_outer
    (s:Fin 3→K) (hs:s≠0) (R:Submodule K (Fin 3→K))
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C∈thinFamily s R) :
    ∃ r∈R,C=Matrix.vecMulVec s r := by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hs
  let r:Fin 3→K:=(s p)⁻¹ • (fun j=>C p j)
  have hr:r∈R:=Submodule.smul_mem _ _ (hC.2 p)
  refine ⟨r,hr,?_⟩
  ext i j
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp (hC.1 j)
  have hap:=congrFun ha p
  have hai:=congrFun ha i
  have he:r j=a := by
    change (s p)⁻¹*C p j=a
    rw [← hap]
    change (s p)⁻¹*(a*s p)=a
    field_simp
    <;> ring
  simp [Matrix.vecMulVec_apply,he,← hai,mul_comm]

theorem reversed_thin_coeff_eq_alpha
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (b r:Fin 3→K) (i:I) :
    T.reverse.gamma (Matrix.vecMulVec b r) i=T.alpha (Matrix.vecMulVec r b) i := by
  have hh:=transpose_gamma T.rotate (Matrix.vecMulVec r b) i
  simpa [Matrix.transpose_vecMulVec,MatrixTape.rotate,MatrixTape.reverse,
    MatrixTape.alpha] using hh

theorem effective_constant_thin_family
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta f:Fin 3→L) (u v b:Fin 3→K) (x y g:L) (hb:b≠0)
    (hxy:LinearIndependent K (![x,y]:Fin 2→L)) (hg:g≠0)
    (hη:∀ j,eta j=u j • x+v j • y) (hf:∀ j,f j=b j • g) :
    let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)
    let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
    supported T.reverse G (thinFamily b H) ∧
      ∀ i∈G,coeffForm T.reverse (thinFamily b H) i≠0 := by
  classical
  dsimp only
  constructor
  · intro C hC i hi
    have hz:normalEvaluation (K:=K) eta f (T.U i)=0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    have hα:=constant_normal_line_equations T eta f u v b x y g hη hf hxy hg i hz
    obtain ⟨r,hr,rfl⟩:=thinFamily_outer b hb _ C hC
    obtain ⟨c,d,hrcd⟩:=Submodule.mem_span_pair.mp hr
    rw [reversed_thin_coeff_eq_alpha,← hrcd]
    have he:Matrix.vecMulVec (c • u+d • v) b=
        c • Matrix.vecMulVec u b+d • Matrix.vecMulVec v b := by
      ext q p
      simp [Matrix.vecMulVec_apply,add_mul,mul_assoc]
    rw [he]
    change T.alphaLin (_+_) i=0
    rw [map_add,Pi.add_apply,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
    change c • T.alpha (Matrix.vecMulVec u b) i+d • T.alpha (Matrix.vecMulVec v b) i=0
    rw [hα.1,hα.2,smul_zero,smul_zero,add_zero]
  · intro i hi hzero
    have hi0 : normalEvaluation (K:=K) eta f (T.U i)≠0:=(Finset.mem_filter.mp hi).2
    have htest (r:Fin 3→K) (hr:r∈Submodule.span K ({u,v}:Set (Fin 3→K))) :
        Matrix.vecMulVec b r∈thinFamily b (Submodule.span K ({u,v}:Set (Fin 3→K))) := by
      constructor
      · intro j
        exact Submodule.mem_span_singleton.mpr ⟨r j,by funext k; simp [Matrix.vecMulVec_apply,mul_comm]⟩
      · intro j
        exact Submodule.smul_mem _ _ hr
    have hu:=LinearMap.congr_fun hzero ⟨Matrix.vecMulVec b u,htest u (Submodule.subset_span (by simp))⟩
    have hv:=LinearMap.congr_fun hzero ⟨Matrix.vecMulVec b v,htest v (Submodule.subset_span (by simp))⟩
    change T.reverse.gamma (Matrix.vecMulVec b u) i=0 at hu
    change T.reverse.gamma (Matrix.vecMulVec b v) i=0 at hv
    rw [reversed_thin_coeff_eq_alpha] at hu hv
    apply hi0
    rw [constant_normal_eval_identity T eta f u v b x y g hη hf (hxy.ne_zero 0) i,hu,hv,zero_smul,zero_smul,add_zero,mul_zero]

#print axioms thinFamily_outer
#print axioms reversed_thin_coeff_eq_alpha
#print axioms effective_constant_thin_family
end M3NoConic
/- END ORIGINAL LineThinReduction -/
/- BEGIN ORIGINAL MinorityDim -/

/-! Once the complementary held bank is full, any other annihilator
test space confined to the same physical source line can remove three
actual pivot labels. Thus its dimension is at most 3 on 13 labels and
at most 2 on 11 labels. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem full_bank_plane_test_dimension
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:G.card=13 ∨ G.card=11)
    (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (p:Fin 3→K) (hp:p≠0) (hcol:∀ C∈E,leftApply p C=0)
    (hU:activeU T G=⊤) :
    (G.card=13→Module.finrank K E≤3) ∧ (G.card=11→Module.finrank K E≤2) := by
  classical
  have hmass:=projected_rowBank_rank T G (⊤:Submodule K (Fin 3→K)) (by rw [hU]; exact le_top) p hp
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hmass
  obtain ⟨D,hDG,hli,hspan⟩:=literal_basis_subset (K:=K) (fun i=>leftApply p (T.U i)) G
  have hD:=finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) (fun i=>leftApply p (T.U i)) D)=Fintype.card {i//i∈D} at hD
  rw [hspan,Fintype.card_coe] at hD
  obtain ⟨L,hL⟩:=linear_interpolate hli (fun i:{i//i∈D}=>T.U i.val)
  obtain ⟨T',hT',hE',_⟩:=graphWDeletion_native_test h.rotate p L G D E hE hcol (fun i hi=>hL ⟨i,hi⟩)
  let G' := (G\D).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3))
  have hG':G'.card=G.card-D.card := by simp [G',Finset.card_sdiff,Finset.inter_eq_left.mpr hDG]
  constructor
  · intro hn
    by_contra! hbig
    have hh:=native_f_ge_four hT'.rotate.rotate (by simp) (by simp) (by simp) G' E hE' (by omega)
    omega
  · intro hn
    by_contra! hbig
    by_cases h3:Module.finrank K E=3
    · have hh:=native_three hT'.rotate.rotate (by simp) (by simp) G' E hE' h3
      norm_num at hh
      omega
    · have hh:=native_f_ge_four hT'.rotate.rotate (by simp) (by simp) (by simp) G' E hE' (by omega)
      omega

#print axioms full_bank_plane_test_dimension
end M3NoConic
/- END ORIGINAL MinorityDim -/
/- BEGIN ORIGINAL ThinFrame -/
/-! Full physical source-line frame from a fixed majority normal.
Exact small support is 8 or 10, with native held banks and precise
dimensions. The minority normal's complementary tester family forces
the large V bank to be full, and its own shadow to have dimension at
most 3 or 2 respectively. -/
open scoped BigOperators Matrix
namespace M3NoConic
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [DecidableEq L]
variable [Fintype I] [DecidableEq I]

theorem transpose_labelSpan
    (v:I→Matrix (Fin 3) (Fin 3) K) (G:Finset I) :
    (labelSpan (K:=K) v G).map (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).toLinearMap=
      labelSpan (K:=K) (fun i=>(v i).transpose) G := by
  unfold labelSpan
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨M,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨v i,⟨i,rfl⟩,rfl⟩

theorem transpose_labelSpan_finrank
    (v:I→Matrix (Fin 3) (Fin 3) K) (G:Finset I) :
    Module.finrank K (labelSpan (K:=K) (fun i=>(v i).transpose) G)=
      Module.finrank K (labelSpan (K:=K) v G) := by
  have hh:=(Submodule.equivMapOfInjective _
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) K K).injective (labelSpan (K:=K) v G)).finrank_eq
  rw [transpose_labelSpan] at hh
  exact hh.symm

theorem transpose_labelSpan_column_to_row
    (v:I→Matrix (Fin 3) (Fin 3) K) (G:Finset I)
    (H:Submodule K (Fin 3→K))
    (hH:columnBank H≤labelSpan (K:=K) (fun i=>(v i).transpose) G) :
    rowOnlyBank H≤labelSpan (K:=K) v G := by
  intro M hM
  have he:M.transpose∈labelSpan (K:=K) (fun i=>(v i).transpose) G:=hH (fun j=>hM j)
  rw [← transpose_labelSpan] at he
  obtain ⟨N,hN,hNM⟩:=he
  have hh:N=M:=Matrix.transpose_injective hNM
  rwa [← hh]

theorem transpose_labelSpan_row_to_column
    (v:I→Matrix (Fin 3) (Fin 3) K) (G:Finset I)
    (H:Submodule K (Fin 3→K))
    (hH:rowOnlyBank H≤labelSpan (K:=K) (fun i=>(v i).transpose) G) :
    columnBank H≤labelSpan (K:=K) v G := by
  intro M hM
  have he:M.transpose∈labelSpan (K:=K) (fun i=>(v i).transpose) G:=hH (fun j=>hM j)
  rw [← transpose_labelSpan] at he
  obtain ⟨N,hN,hNM⟩:=he
  have hh:N=M:=Matrix.transpose_injective hNM
  rwa [← hh]

theorem constant_majority_thin_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta f g:Fin 3→L) (u v b:Fin 3→K) (x y z:L)
    (hb:b≠0) (hg:g≠0) (hz:z≠0) (huv:LinearIndependent K (![u,v]:Fin 2→Fin 3→K))
    (hxy:LinearIndependent K (![x,y]:Fin 2→L))
    (hη:∀ j,eta j=u j • x+v j • y) (hf:∀ j,f j=b j • z)
    (hcover:∀ i,normalEvaluation (K:=K) eta f (T.U i)*normalEvaluation (K:=K) eta g (T.U i)=0)
    (h10:(Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)).card≤10) :
    let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)
    let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
    let J:=Finset.univ\G
    let d:=Module.finrank K (normalEvaluation (K:=K) eta g).range
    rowOnlyBank (K∙b)≤activeU T.rotate.rotate G ∧
      columnBank H≤activeU T.rotate G ∧
      activeV T J=⊤ ∧
      ((G.card=8 ∧ Module.finrank K (activeU T.rotate.rotate G)=5 ∧
        (∀ i∈G,T.V i∈columnBank H) ∧ d≤3) ∨
       (G.card=10 ∧ Module.finrank K (activeU T.rotate.rotate G)=6 ∧
        Module.finrank K (activeV T G)≤7 ∧ d≤2)) := by
  classical
  dsimp only
  let G:=Finset.univ.filter (fun i=>normalEvaluation (K:=K) eta f (T.U i)≠0)
  let J:=Finset.univ\G
  let H:=Submodule.span K ({u,v}:Set (Fin 3→K))
  let E:=thinFamily b H
  have huvset:Set.range (![u,v]:Fin 2→Fin 3→K)={u,v} := by ext a; simp [or_comm]
  have hH:Module.finrank K H=2 := by
    unfold H
    rw [← huvset,finrank_span_eq_card huv,Fintype.card_fin]
  obtain ⟨hE,hact⟩:=effective_constant_thin_family T eta f u v b x y z hb hxy hz hη hf
  have hc:=thinFamily_count h.reverse (by omega) b hb H hH G hE h10 hact
  have hWpoint:=thinFamily_native_U_bank h.reverse b hb H hH G hE
  have hWrow:rowOnlyBank (K∙b)≤activeU T.rotate.rotate G :=
    transpose_labelSpan_column_to_row T.W G _ hWpoint
  have hVcol:columnBank H≤activeU T.rotate G := by
    have hh:=le_trans (show rowOnlyBank H≤rowOnlyBank (P:=Fin 3) (rowAggregate E) from
      fun M hM j=>thinFamily_row_contains b hb H (hM j))
      (rowOnlyBank_le_activeV h.reverse G E hE)
    exact transpose_labelSpan_row_to_column T.V G H hh
  have h8or10:(G.card=8 ∧ Module.finrank K (activeU T.rotate.rotate G)=5) ∨
      (G.card=10 ∧ Module.finrank K (activeU T.rotate.rotate G)=6) := by
    have he:Module.finrank K (activeU T.reverse G)=Module.finrank K (activeU T.rotate.rotate G):=
      transpose_labelSpan_finrank T.W G
    rcases hc with h8|h10'
    · exact Or.inl ⟨h8.1,by omega⟩
    · exact Or.inr ⟨h10'.1,by omega⟩
  have hminor:∀ i∈G,normalEvaluation (K:=K) eta g (T.U i)=0 := by
    intro i hi
    exact (mul_eq_zero.mp (hcover i)).resolve_left (Finset.mem_filter.mp hi).2
  let E':=normalTestFamily (K:=K) eta g
  have hE':supported T.rotate J E' := normalTestFamily_supported T eta g G hminor
  have hE'H:colAggregate E'=H:=normalTestFamily_colAggregate eta g hg u v x y hxy hη
  have hVlarge:columnBank H≤activeU T.rotate J := by
    rw [← hE'H]
    exact columnBank_le_activeU h.rotate J E' hE'
  have hfull:=complementary_full_V h hI G b hb hWrow h8or10 H hH hVlarge
  obtain ⟨r,hr,hru,hrv⟩:=independent_pair_annihilator u v huv
  have hHker:H≤(dotLin r).ker := by
    apply Submodule.span_le.mpr
    intro a ha
    simp [H] at ha
    rcases ha with rfl|rfl
    · exact LinearMap.mem_ker.mpr hru
    · exact LinearMap.mem_ker.mpr hrv
  have hcol:∀ C∈E',leftApply r C=0 := by
    intro C hC
    funext j
    have hh:(fun k=>C k j)∈H:=hE'H ▸ (test_le_doubleBank E' hC).1 j
    simpa [leftApply_eq_vecMul,Matrix.vecMul,dotLin] using LinearMap.mem_ker.mp (hHker hh)
  have hJc:J.card=21-G.card:=by rw [show J=Finset.univ\G from rfl,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI]
  have hd:=full_bank_plane_test_dimension h.rotate J (by rcases h8or10 with h8|h10'; exact Or.inl (by omega); exact Or.inr (by omega))
    E' hE' r hr hcol hfull
  have hdE:Module.finrank K E'=Module.finrank K (normalEvaluation (K:=K) eta g).range := normalTestFamily_finrank eta g
  rw [hdE] at hd
  refine ⟨hWrow,hVcol,hfull,?_⟩
  rcases hc with h8|h10'
  · refine Or.inl ⟨h8.1,?_,?_,hd.1 (by omega)⟩
    · have he:=transpose_labelSpan_finrank T.W G
      exact he ▸ h8.2.1
    · intro i hi
      simpa [MatrixTape.reverse] using h8.2.2 i hi
  · refine Or.inr ⟨h10'.1,?_,?_,hd.2 (by omega)⟩
    · have he:=transpose_labelSpan_finrank T.W G
      exact he ▸ h10'.2.1
    · have he:=transpose_labelSpan_finrank T.V G
      exact he ▸ h10'.2.2

#print axioms transpose_labelSpan
#print axioms transpose_labelSpan_finrank
#print axioms transpose_labelSpan_column_to_row
#print axioms transpose_labelSpan_row_to_column
#print axioms constant_majority_thin_frame
end M3NoConic
/- END ORIGINAL ThinFrame -/
