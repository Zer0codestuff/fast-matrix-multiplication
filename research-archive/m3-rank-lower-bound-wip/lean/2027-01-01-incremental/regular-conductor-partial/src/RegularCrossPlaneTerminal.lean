import RegularCrossRankBridge
import RegularQ5GroupClosure
/-! Native contradiction when the literal right responder directions
are confined to a plane.  The cross-specialization theorem discharges
this plane for four or more distinct projective groups. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I J:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem native_responders_right_plane_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (a k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hgroup:∀ i,(T.W i).mulVec a≠0→(T.V i).mulVec k∈H) : False := by
  have hd:=laneAnnihilator_finrank H
  rw [Fintype.card_fin] at hd
  have hL:laneAnnihilator H≠⊥:=by intro he;rw [he,finrank_bot] at hd;omega
  obtain ⟨s,hs,hs0⟩:=(Submodule.ne_bot_iff _).mp hL
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hs0
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  let theta:Fin 3→K:=Pi.single j (s j)⁻¹
  let u:Fin 3→K:=Pi.single p (a p)⁻¹
  let A:=Matrix.vecMulVec theta u
  let B:=Matrix.vecMulVec k s
  have htheta:dotProduct s theta=1:=by simp [theta,dotProduct_single,mul_inv_cancel₀ hj]
  have hu:dotProduct u a=1:=by simp [u,single_dotProduct,inv_mul_cancel₀ hp]
  have hBA:(B*A).mulVec a=k:=by
    rw [←Matrix.mulVec_mulVec]
    change (Matrix.vecMulVec k s).mulVec ((Matrix.vecMulVec theta u).mulVec a)=k
    have hA:(Matrix.vecMulVec theta u).mulVec a=theta:=by rw [Matrix.vecMulVec_mulVec,hu,op_smul_eq_smul,one_smul]
    rw [hA,Matrix.vecMulVec_mulVec,htheta,op_smul_eq_smul,one_smul]
  have hsum:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M.mulVec a) (h.mul_eq A B)
  change (∑ i,(T.alpha A i*T.beta B i)•T.W i).mulVec a=(B*A).mulVec a at hsum
  rw [Matrix.sum_mulVec,hBA] at hsum
  simp_rw [Matrix.smul_mulVec] at hsum
  have hz:(∑ i,(T.alpha A i*T.beta B i)•(T.W i).mulVec a)=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hw:(T.W i).mulVec a=0
    · rw [hw,smul_zero]
    · have hβ:T.beta B i=0:=by
        rw [show T.beta B i=dotProduct s ((T.V i).mulVec k) from beta_outer_column_eval T k s i]
        exact (Submodule.mem_dualAnnihilator (dotLin s)).mp hs _ (hgroup i hw)
      rw [hβ,mul_zero,zero_smul]
  exact hk (hsum.symm.trans hz)

theorem RegularResponseRows.fixed_rank_three_many_groups_impossible
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (a kMask k:Fin 3→K) (ha:a≠0) (hk:k≠0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB kMask wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB kMask wg).val=Matrix.vecMulVec k c.g)
    (hV:∀ i∉G,(T.V i).mulVec k=0)
    (hgen:FixedResponderMomentGeneric T eta a k) (hm:∀ i∈G,T.maskLin eta kMask i≠0)
    (hCross:FixedCrossRankGeneric T eta a k)
    (hL:Module.finrank K (dyadTwoBank (fun i:G=>(T.W i.val).mulVec a) (partialWordVector T eta G wf wg))≤3)
    (rep:J→G) (hJ:4≤Fintype.card J)
    (hlnz:∀ j,(T.W (rep j).val).mulVec a≠0)
    (hvnz:∀ j,(T.V (rep j).val).mulVec k≠0)
    (hlpair:∀ i j,i≠j→(T.W (rep i).val).mulVec a∉K∙(T.W (rep j).val).mulVec a)
    (hvpair:∀ i j,i≠j→(T.V (rep i).val).mulVec k∉K∙(T.V (rep j).val).mulVec k)
    (hcover:∀ i:G,(T.W i.val).mulVec a≠0→partialWordVector T eta G wf wg i≠0→
      ∃ j,partialWordVector T eta G wf wg i∈K∙partialWordVector T eta G wf wg (rep j)) : False := by
  have hNo4:=c.fixed_cross_no_four heta G hB a kMask k wf wg hf hg hCross hL
  obtain ⟨H,hH,hHmem⟩:=cross_family_rank_three_plane (fun j=>(T.W (rep j).val).mulVec a) (fun j=>(T.V (rep j).val).mulVec k)
    hJ hlnz hvnz hlpair hvpair (fun f x=>hNo4 (rep∘f) x)
  apply native_responders_right_plane_impossible h a k ha hk H hH
  intro i hi
  by_cases hI:i∈G
  · by_cases hz:partialWordVector T eta G wf wg ⟨i,hI⟩=0
    · have hh:(T.V i).mulVec k=0:=by
        apply c.generic_project_zero_literal heta a k hgen i
        rw [←c.partial_special_projective_values G hB kMask k wf wg hf hg ⟨i,hI⟩,hz,smul_zero]
      rw [hh];exact Submodule.zero_mem _
    · obtain ⟨j,hj⟩:=hcover ⟨i,hI⟩ hi hz
      have hh:=c.partial_same_word_direction_literal heta G hB a kMask k wf wg hf hg hm hgen ⟨i,hI⟩ (rep j) hj
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (hHmem j)) hh
  · rw [hV i hI];exact Submodule.zero_mem _

#print axioms RegularResponseRows.fixed_rank_three_many_groups_impossible
end M3Atoms
