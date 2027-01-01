import RegularI5JordanHalfProjection
import RegularDyadLeftSelectors
/-! The three-dimensional physical H projection of the f(theta)=0
bank separates into literal right-direction groups. The basis uses
only active labels, which is essential before excluding the last
possible inactive label. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

def jordanHalfRightMap (f g:Fin 3→K):Matrix (Fin 2×Fin 2) (Fin 3) K→ₗ[K]Matrix (Fin 2×Fin 2) (Fin 2) K where
  toFun M:=M*literalRightProbeMatrix f g
  map_add' X Y:=Matrix.add_mul _ _ _
  map_smul' t X:=Matrix.smul_mul _ _ _

theorem RegularResponseRows.jordanHalfRightMap_dyad
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (X:Fin 2×Fin 2→K) (v:Fin 3→K):
    jordanHalfRightMap c.f c.g (Matrix.vecMulVec X v)=Matrix.vecMulVec X (c.project v):=by
  change Matrix.vecMulVec X v*literalRightProbeMatrix c.f c.g=_
  rw [Matrix.vecMulVec_mul]
  ext p q
  fin_cases q <;>simp [literalRightProbeMatrix,RegularResponseRows.project,Matrix.vecMul,Matrix.vecMulVec_apply,dotProduct,mul_comm]

structure JordanHalfGroupFrame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit) (G:Finset I) where
  e:Fin 3→I
  p:Fin 3→Fin 2×Fin 2→K
  hG:∀ j,e j∈G
  hV:∀ j,(T.V (e j)).mulVec (unitVec 0)≠0
  hp:∀ j k,dotProduct (p j) (jordanHalfLeft (T.W (e k)))=if j=k then 1 else 0
  hLeft:∀ i∈G,(T.V i).mulVec (unitVec 0)≠0→jordanHalfLeft (T.W i)=∑ j,dotProduct (p j) (jordanHalfLeft (T.W i))•jordanHalfLeft (T.W (e j))
  hGroup:∀ i∈G,∀ j,dotProduct (p j) (jordanHalfLeft (T.W i))≠0→(T.V i).mulVec (unitVec 0)∈K∙(T.V (e j)).mulVec (unitVec 0)
  hEq:(selectorDyadMap (fun j=>jordanHalfLeft (T.W (e j))) (fun j=>(T.V (e j)).mulVec (unitVec 0))).range=
    dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 0))
  hRank:Module.finrank K (dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 0)))=3
  hInj:Function.Injective ((jordanHalfRightMap c.f c.g).domRestrict
    (dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec (unitVec 0))))

theorem RegularResponseRows.jordan_half_group_frame
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    (c:RegularResponseRows h eta z 1 rankOneJordanUnit)
    (G:Finset I) (a:Fin 3→K) (heta:eta≠0)
    (hgen:FixedResponderMomentGeneric T eta a (unitVec 0))
    (hLeft:Module.finrank K ((labelSpan (K:=K) T.W (G\inactiveLiteralLabels T G (unitVec 0))).map jordanBinaryCut)=3)
    (hRank:Module.finrank K (dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val))
      (fun i:G=>c.project ((T.V i.val).mulVec (unitVec 0))))≤3):Nonempty (JordanHalfGroupFrame c G):=by
  classical
  let k:=unitVec (K:=K) 0
  let J:=G\inactiveLiteralLabels T G k
  let X:J→Fin 2×Fin 2→K:=fun i=>jordanHalfLeft (T.W i.val)
  let v:J→Fin 3→K:=fun i=>(T.V i.val).mulVec k
  let L:=dyadTwoBank X v
  have hJ:J⊆G:=Finset.sdiff_subset
  have hv(i:J):v i≠0:=by
    intro hz
    exact (Finset.mem_sdiff.mp i.property).2 (Finset.mem_filter.mpr ⟨hJ i.property,hz⟩)
  have hDL:Module.finrank K (Submodule.span K (Set.range X))=3:=by
    have he:Submodule.span K (Set.range X)=((labelSpan (K:=K) T.W J).map jordanBinaryCut).map jordanHalfFunction:=by
      rw [labelSpan,Submodule.map_span,Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨i,rfl⟩;exact ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
      · rintro ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
    rw [he,←(Submodule.equivMapOfInjective _ jordanHalfFunction_injective _).finrank_eq]
    exact hLeft
  obtain ⟨e,p,hp,hcoord,hNZ⟩:=finite_left_bank_selectors X 3 hDL
  have hb(j:Fin 3):c.project (v (e j))≠0:=by
    intro hz
    have hh:v (e j)∈c.project.ker:=LinearMap.mem_ker.mpr hz
    rw [c.project_ker heta] at hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have ht0:t≠0:=fun he=>hv (e j) (by rw [he,zero_smul] at ht;exact ht.symm)
    apply hgen.1 (e j).val (e j).val
    have hn:eta=t⁻¹•v (e j):=by rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]
    rw [hn,sup_idem]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hProj:Module.finrank K (dyadTwoBank X (fun i=>c.project (v i)))≤3:=by
    apply le_trans (Submodule.finrank_mono ?_) hRank
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨⟨i.val,hJ i.property⟩,rfl⟩
  have hLift(i:J)(j:Fin 3)(hr:c.project (v i)∈K∙c.project (v (e j))):v i∈K∙v (e j):=
    c.projective_lift_of_avoidance heta _ _ (hgen.1 i.val (e j).val) hr
  have hL:=literal_dyad_bank_of_independent_left X v c.project e p hp hcoord hb hProj hLift
  have hGroup(i:J)(j:Fin 3)(hi:dotProduct (p j) (X i)≠0):v i∈K∙v (e j):=
    hLift i j (selectorDyadMap_right_coordinates X (fun i=>c.project (v i)) e p hp hb hProj i j hi)
  let H:=dyadTwoBank (fun i:G=>jordanHalfLeft (T.W i.val)) (fun i:G=>(T.V i.val).mulVec k)
  have hEq:L=H:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨⟨i.val,hJ i.property⟩,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      by_cases hz:(T.V i.val).mulVec k=0
      · change Matrix.vecMulVec (jordanHalfLeft (T.W i.val)) ((T.V i.val).mulVec k)∈L
        rw [hz,Matrix.vecMulVec_zero];exact Submodule.zero_mem _
      · have hi:i.val∈J:=Finset.mem_sdiff.mpr ⟨i.property,fun hh=>hz (Finset.mem_filter.mp hh).2⟩
        exact Submodule.subset_span ⟨⟨i.val,hi⟩,rfl⟩
  let F:=selectorDyadMap (X∘e) (v∘e)
  let P:=jordanHalfRightMap c.f c.g
  have hF:Function.Injective F:=selectorDyadMap_injective _ _ p hp (fun j=>hv (e j))
  have hPH:Function.Injective (P.comp F):=by
    have he:P.comp F=selectorDyadMap (X∘e) ((fun i=>c.project (v i))∘e):=by
      apply LinearMap.ext
      intro u
      ext p q
      change P (∑ j,u j•Matrix.vecMulVec (X (e j)) (v (e j))) p q=_
      simp only [map_sum,map_smul]
      dsimp [P]
      simp only [c.jordanHalfRightMap_dyad]
      rfl
    rw [he]
    exact selectorDyadMap_injective _ _ p hp hb
  have hFH:F.range=H:=hL.trans hEq
  have hdim:Module.finrank K H=3:=by
    rw [←hFH,LinearMap.finrank_range_of_inj hF,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have hPi:Function.Injective (P.domRestrict H):=by
    intro u v' he
    obtain ⟨x,hx⟩:u.val∈F.range:=hFH.symm ▸ u.property
    obtain ⟨y,hy⟩:v'.val∈F.range:=hFH.symm ▸ v'.property
    have heq:x=y:=hPH (by change P (F x)=P (F y);rw [hx,hy];exact he)
    apply Subtype.ext
    rw [←hx,←hy,heq]
  refine ⟨⟨fun j=>(e j).val,p,fun j=>hJ (e j).property,fun j=>hv (e j),hp,?_,?_,hFH,hdim,hPi⟩⟩
  · intro i hi hv'
    have hj:i∈J:=Finset.mem_sdiff.mpr ⟨hi,fun hh=>hv' (Finset.mem_filter.mp hh).2⟩
    exact hcoord ⟨i,hj⟩
  · intro i hi j hij
    by_cases hz:(T.V i).mulVec k=0
    · rw [hz];exact Submodule.zero_mem _
    · have hJ':i∈J:=Finset.mem_sdiff.mpr ⟨hi,fun hh=>hz (Finset.mem_filter.mp hh).2⟩
      exact hGroup ⟨i,hJ'⟩ j hij

#print axioms RegularResponseRows.jordan_half_group_frame
end M3Atoms
