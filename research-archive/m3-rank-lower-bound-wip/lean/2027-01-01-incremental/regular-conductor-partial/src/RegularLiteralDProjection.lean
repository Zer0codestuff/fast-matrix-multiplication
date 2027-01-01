import RegularQ5MomentSaturation
import RegularRightProbe
/-! Project the full retained span onto the two nonspecial physical
rows, evaluated at the genuine two-word frame. At most six pure
special coordinates are lost. The resulting bank is exactly the
right projection of the literal D generators, up to unit scalings. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I Z:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

def twoWordFrame (wf wg:Z):Fin 2→Z:=![wf,wg]

def responseDropPair (axes:Fin 2→Fin 3) (wf wg:Z) :
    (Z→ₗ[K]Matrix (Fin 3) (Fin 3) K)→ₗ[K]Matrix (Fin 2×Fin 3) (Fin 2) K where
  toFun F:=Matrix.of fun p q=>F (twoWordFrame wf wg q) (axes p.1) p.2
  map_add' F H:=rfl
  map_smul' t F:=rfl

def responseSpecialPair (j:Fin 3) (wf wg:Z) :
    (Z→ₗ[K]Matrix (Fin 3) (Fin 3) K)→ₗ[K]Matrix (Fin 3) (Fin 2) K where
  toFun F:=Matrix.of fun p q=>F (twoWordFrame wf wg q) j p
  map_add' F H:=rfl
  map_smul' t F:=rfl

theorem response_drop_frame_rank_budget
    (L:Submodule K (Z→ₗ[K]Matrix (Fin 3) (Fin 3) K)) (axes:Fin 2→Fin 3) (j:Fin 3) (wf wg:Z)
    (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p) (hframe:∀ w:Z,∃ a b:K,w=a•wf+b•wg) :
    Module.finrank K L≤Module.finrank K (L.map (responseDropPair axes wf wg))+6:=by
  let D:=(responseDropPair (K:=K) axes wf wg).domRestrict L
  let P:=(responseSpecialPair (K:=K) j wf wg).domRestrict L
  have hker:Function.Injective (P.domRestrict D.ker):=by
    intro F H he
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨a,b,rfl⟩:=hframe w
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    have heF (q:Fin 2):F.val.val (twoWordFrame wf wg q)=H.val.val (twoWordFrame wf wg q):=by
      ext p r
      rcases hcover p with heq|⟨i,hi⟩
      · rw [heq]
        exact congrFun (congrFun he r) q
      · rw [←hi]
        have h0:=LinearMap.mem_ker.mp F.property
        have h1:=LinearMap.mem_ker.mp H.property
        have e0:=congrFun (congrFun h0 (i,r)) q
        have e1:=congrFun (congrFun h1 (i,r)) q
        exact e0.trans e1.symm
    rw [show (F.val.val wf)=H.val.val wf from heF 0,show (F.val.val wg)=H.val.val wg from heF 1]
  have hd:Module.finrank K D.ker≤6:=by
    have hh:=Submodule.finrank_le (P.domRestrict D.ker).range
    rw [LinearMap.finrank_range_of_inj hker,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self] at hh
    exact hh
  letI : Module.Free K L:=Module.Free.of_divisionRing K L
  have hdim:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=L) (V₂:=Matrix (Fin 2×Fin 3) (Fin 2) K) D
  rw [LinearMap.range_domRestrict] at hdim
  omega

theorem RegularResponseRows.literal_right_projection_bank
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (G:Finset I) (hB:Function.Injective (partialBetaLin T G))
    (axes:Fin 2→Fin 3) (k:Fin 3→K) (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (hm:∀ i∈G,T.maskLin eta k i≠0) :
    (literalDMap T G axes k).range.map (literalRightProbeMap c.f c.g)=
      (partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg):=by
  classical
  let L:=literalDMap T G axes k
  let S:=partialSecondSpanMap T eta G
  let F:=literalRightProbeMap c.f c.g
  let P:=responseDropPair (K:=K) axes wf wg
  have hcol(i:G):F (L (Pi.single i 1))=T.maskLin eta k i.val•P (S (Pi.single i 1)):=by
    have hL:L (Pi.single i 1)=Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k):=by
      simp [L,literalDMap,bankMap,Pi.single_apply,ite_smul]
    rw [hL]
    ext p q
    have he:=congrFun (c.partial_special_projective_values G hB k k wf wg hf hg i) q
    have hS (w:partialSecondConductor T eta G):S (Pi.single i 1) w=w.val i•T.W i.val:=by
      change (∑ j:G,((Pi.single i 1 : G→K) j*w.val j)•T.W j.val)=_
      simp [Pi.single_apply,ite_mul]
    change (Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k)*literalRightProbeMatrix c.f c.g) p q=
      T.maskLin eta k i.val*(S (Pi.single i 1) (twoWordFrame wf wg q) (axes p.1) p.2)
    rw [Matrix.vecMulVec_mul,hS]
    fin_cases q <;> simp [Matrix.vecMulVec_apply,Matrix.vecMul,literalRightProbeMatrix,dropResponseRows,Matrix.smul_apply,smul_eq_mul,twoWordFrame,dotProduct_comm,
      RegularResponseRows.project,partialWordVector,Pi.smul_apply] at he ⊢ <;> rw [←he]
    · change T.W i.val (axes p.1) p.2*(T.maskLin eta k i.val*wf.val i)=_;ring
    · change T.W i.val (axes p.1) p.2*(T.maskLin eta k i.val*wg.val i)=_;ring
  have hLrange:(L.range.map F)=(F.comp L).range:=by rw [LinearMap.range_comp]
  have hSrange:(S.range.map P)=(P.comp S).range:=by rw [LinearMap.range_comp]
  rw [hLrange,hSrange]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    have hx:x=∑ i:G,x i•Pi.single i 1:=by funext j;simp [Pi.single_apply]
    rw [hx,map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    apply Submodule.smul_mem
    change F (L (Pi.single i 1))∈(P.comp S).range
    rw [hcol]
    exact Submodule.smul_mem _ _ ⟨Pi.single i 1,rfl⟩
  · rintro _ ⟨x,rfl⟩
    have hx:x=∑ i:G,x i•Pi.single i 1:=by funext j;simp [Pi.single_apply]
    rw [hx,map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    apply Submodule.smul_mem
    have hh:F (L (Pi.single i 1))∈(F.comp L).range:=⟨Pi.single i 1,rfl⟩
    rw [hcol] at hh
    have hk:=(F.comp L).range.smul_mem (T.maskLin eta k i.val)⁻¹ hh
    rwa [smul_smul,inv_mul_cancel₀ (hm i.val i.property),one_smul] at hk

#print axioms response_drop_frame_rank_budget
#print axioms RegularResponseRows.literal_right_projection_bank
end M3Atoms
