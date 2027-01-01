import RegularLiteralDProjection
import RegularLiteralD8
import RegularLiteralSingleton
import RegularI5TwoQuotient
/-! Native projected outer bank for the two-independent-quotient-row
I5 chart. Deleting the special physical row leaves a literal dyad
bank of rank at most seven because the retained alpha kernel has
dimension nine. Two distinct row directions then give an exact
kernel mass for projection at the old station column. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I Z:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

def projectedResponsePair (axes:Fin 2→Fin 3) (wf wg:Z):
    (Z→ₗ[K](Fin 3→K))→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun F:=fun p q=>F (twoWordFrame wf wg q) (axes p)
  map_add' F H:=rfl
  map_smul' t F:=rfl

def projectedOuterPair (v:Fin 3→K):Matrix (Fin 2) (Fin 2) K→ₗ[K]Matrix (Fin 2×Fin 3) (Fin 2) K where
  toFun B:=fun p q=>v p.2*B p.1 q
  map_add' B C:=by ext p q;change v p.2*(B p.1 q+C p.1 q)=v p.2*B p.1 q+v p.2*C p.1 q;ring
  map_smul' t B:=by ext p q;change v p.2*(t*B p.1 q)=t*(v p.2*B p.1 q);ring

def projectedPairEval (a:Fin 3→K):Matrix (Fin 2×Fin 3) (Fin 2) K→ₗ[K]Matrix (Fin 2) (Fin 2) K where
  toFun B:=fun p q=>∑ j:Fin 3,a j*B (p,j) q
  map_add' B C:=by
    ext p q
    change (∑ j:Fin 3,a j*(B (p,j) q+C (p,j) q))=(∑ j:Fin 3,a j*B (p,j) q)+(∑ j:Fin 3,a j*C (p,j) q)
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' t B:=by
    ext p q
    change (∑ j:Fin 3,a j*(t*B (p,j) q))=t*(∑ j:Fin 3,a j*B (p,j) q)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j hj;ring

theorem projectedPairEval_outer (a v:Fin 3→K) (B:Matrix (Fin 2) (Fin 2) K):
    projectedPairEval a (projectedOuterPair v B)=dotProduct v a•B:=by
  ext p q
  change (∑ j:Fin 3,a j*(v j*B p q))=dotProduct v a*B p q
  rw [dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j hj;ring

theorem responseDropPair_outer (axes:Fin 2→Fin 3) (wf wg:Z) (v:Fin 3→K) (r:Z→ₗ[K](Fin 3→K)):
    responseDropPair axes wf wg (outerResponse v r)=projectedOuterPair v (projectedResponsePair axes wf wg r):=by
  ext p q
  exact mul_comm _ _

theorem retainedAlpha_injective_of_omitted_V_kernel
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (k:Fin 3→K) (hk:k≠0) (hV:∀ i∉G,(T.V i).mulVec k=0):
    Function.Injective (retainedAlphaLin T G):=by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro A hA
  have haz:∀ i∈G,T.alpha A i=0:=by
    intro i hi
    have hh:=congrFun (LinearMap.mem_ker.mp hA) ⟨i,hi⟩
    exact hh
  have hzero(r:Fin 3→K):Matrix.vecMulVec k (Matrix.vecMul r A)=0:=by
    have hh:=literal_alpha_native_outer h G k r hV A
    have hz: (∑ i:G,(T.alpha A i.val*dotProduct r ((T.V i.val).mulVec k))•T.W i.val)=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      rw [haz i.val i.property,zero_mul,zero_smul]
    exact hh.symm.trans hz
  have hAz:∀ r:Fin 3→K,Matrix.vecMul r A=0:=by
    intro r
    apply outer_left_injective k hk
    rw [Matrix.vecMulVec_zero]
    exact hzero r
  rw [Submodule.mem_bot]
  ext p q
  have hh:=congrFun (hAz (unitVec p)) q
  simpa [unitVec,Matrix.vecMul,dotProduct_single_one] using hh

theorem RegularResponseRows.projected_I5_bank_rank_le_seven
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {X Y:Matrix (Fin 3) (Fin 3) K} (c:RegularResponseRows h eta z X Y)
    (G:Finset I) (hG:G.card=16) (hB:Function.Injective (partialBetaLin T G))
    (axes:Fin 2→Fin 3) (k:Fin 3→K) (hk:k≠0) (haxes:∀ j,k (axes j)=0)
    (wf wg:partialSecondConductor T eta G)
    (hf:(PartialRep T eta G hB k wf).val=Matrix.vecMulVec k c.f)
    (hg:(PartialRep T eta G hB k wg).val=Matrix.vecMulVec k c.g)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hm:∀ i∈G,T.maskLin eta k i≠0):
    Module.finrank K ((partialSecondSpanMap T eta G).range.map (responseDropPair axes wf wg))≤7:=by
  have hL:=retained_alpha_literalD_kernel h G axes k haxes hV
  have hD:Module.finrank K (retainedAlphaLin T G).range=9:=by
    simp only [LinearMap.finrank_range_of_inj (retainedAlpha_injective_of_omitted_V_kernel h G k hk hV),Module.finrank_matrix,Fintype.card_fin,Module.finrank_self,mul_one]
  have hd:=Submodule.finrank_mono hL
  rw [hD] at hd
  have hn:=(literalDMap T G axes k).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hn
  rw [←c.literal_right_projection_bank G hB axes k wf wg hf hg hm]
  exact (Submodule.finrank_map_le _ _).trans (by omega)

def projectedSpecialResponsePair (j:Fin 3) (wf wg:Z):(Z→ₗ[K](Fin 3→K))→ₗ[K](Fin 2→K) where
  toFun F:=fun q=>F (twoWordFrame wf wg q) j
  map_add' F H:=rfl
  map_smul' t F:=rfl

theorem projected_response_pair_rank_budget
    (R:Submodule K (Z→ₗ[K](Fin 3→K))) (axes:Fin 2→Fin 3) (j:Fin 3) (wf wg:Z)
    (hcover:∀ p:Fin 3,p=j∨∃ i,axes i=p) (hframe:∀ w:Z,∃ a b:K,w=a•wf+b•wg):
    Module.finrank K R≤Module.finrank K (R.map (projectedResponsePair axes wf wg))+2:=by
  let D:=(projectedResponsePair (K:=K) axes wf wg).domRestrict R
  let P:=(projectedSpecialResponsePair (K:=K) j wf wg).domRestrict R
  have hker:Function.Injective (P.domRestrict D.ker):=by
    intro F H he
    apply Subtype.ext
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨a,b,rfl⟩:=hframe w
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    have heF (q:Fin 2):F.val.val (twoWordFrame wf wg q)=H.val.val (twoWordFrame wf wg q):=by
      funext p
      rcases hcover p with heq|⟨i,hi⟩
      · rw [heq]
        exact congrFun he q
      · rw [←hi]
        have h0:=LinearMap.mem_ker.mp F.property
        have h1:=LinearMap.mem_ker.mp H.property
        have e0:=congrFun (congrFun h0 i) q
        have e1:=congrFun (congrFun h1 i) q
        exact e0.trans e1.symm
    rw [show (F.val.val wf)=H.val.val wf from heF 0,show (F.val.val wg)=H.val.val wg from heF 1]
  have hd:Module.finrank K D.ker≤2:=by
    have hh:=Submodule.finrank_le (P.domRestrict D.ker).range
    rw [LinearMap.finrank_range_of_inj hker,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    exact hh
  letI : Module.Free K R:=Module.Free.of_divisionRing K R
  have hdim:=LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=R) (V₂:=Matrix (Fin 2) (Fin 2) K) D
  rw [LinearMap.range_domRestrict] at hdim
  omega

theorem projected_outer_rank_budget
    (L:Submodule K (Matrix (Fin 2×Fin 3) (Fin 2) K))
    (R1 R2:Submodule K (Matrix (Fin 2) (Fin 2) K)) (a v w x y:Fin 3→K)
    (hva:dotProduct v a=0) (hwa:dotProduct w a=0)
    (hvx:dotProduct v x=1) (hvy:dotProduct v y=0) (hwx:dotProduct w x=0) (hwy:dotProduct w y=1)
    (hV:∀ r∈R1,projectedOuterPair v r∈L) (hW:∀ r∈R2,projectedOuterPair w r∈L):
    Module.finrank K (L.map (projectedPairEval a))+Module.finrank K R1+Module.finrank K R2≤Module.finrank K L:=by
  let F:R1×R2→ₗ[K]Matrix (Fin 2×Fin 3) (Fin 2) K:={
    toFun p:=projectedOuterPair v p.1.val+projectedOuterPair w p.2.val
    map_add' p q:=by simp [map_add,add_assoc,add_left_comm,add_comm]
    map_smul' t p:=by simp [map_smul,smul_add]}
  have hF:F.range≤L⊓(projectedPairEval a).ker:=by
    rintro _ ⟨p,rfl⟩
    refine ⟨L.add_mem (hV _ p.1.property) (hW _ p.2.property),?_⟩
    apply LinearMap.mem_ker.mpr
    change projectedPairEval a (projectedOuterPair v p.1.val+projectedOuterPair w p.2.val)=0
    simp [projectedPairEval_outer,hva,hwa]
  have hi:Function.Injective F:=by
    intro p q he
    apply Prod.ext
    · apply Subtype.ext
      have hh:=congrArg (projectedPairEval x) he
      change projectedPairEval x (projectedOuterPair v p.1.val+projectedOuterPair w p.2.val)=
        projectedPairEval x (projectedOuterPair v q.1.val+projectedOuterPair w q.2.val) at hh
      simpa [map_add,projectedPairEval_outer,hvx,hwx] using hh
    · apply Subtype.ext
      have hh:=congrArg (projectedPairEval y) he
      change projectedPairEval y (projectedOuterPair v p.1.val+projectedOuterPair w p.2.val)=
        projectedPairEval y (projectedOuterPair v q.1.val+projectedOuterPair w q.2.val) at hh
      simpa [map_add,projectedPairEval_outer,hvy,hwy] using hh
  have hd:=Submodule.finrank_mono hF
  rw [LinearMap.finrank_range_of_inj hi,Module.finrank_prod] at hd
  have hb:=finrank_map_inf_ker L (projectedPairEval a)
  omega

#print axioms retainedAlpha_injective_of_omitted_V_kernel
#print axioms RegularResponseRows.projected_I5_bank_rank_le_seven
#print axioms projected_response_pair_rank_budget
#print axioms projected_outer_rank_budget
end M3Atoms
