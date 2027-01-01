import RegularI5HalfStationImage
/-! The pure right class is proper because the station image has
rank two and common left direction. Once its width is one, its
sole frame vector lies in the station kernel and the other two
right classes are distinct. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

open Classical in
theorem SemiHalfGroupFrame.pure_width_le_two
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit} {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (a:Fin 3→K)
    (l:Fin 2→K) (hLine:∀ j,semiStationLeft a (T.W (FR.e j))∈K∙l)
    (hRank:2≤Module.finrank K (selectorDyadMap (fun j=>semiStationLeft a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))).range)
    (j0:Fin 3):
    (Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec (unitVec 2)∈K∙(T.V (FR.e j0)).mulVec (unitVec 2))).card≤2:=by
  classical
  let k:=unitVec (K:=K) 2
  let B:=Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec k∈K∙(T.V (FR.e j0)).mulVec k)
  obtain ⟨j,l',hDist⟩:=rankTwo_common_left_right_span l _ _ hLine hRank
  have hProper:B≠Finset.univ:=by
    intro he
    have hmem(t:Fin 3):(T.V (FR.e t)).mulVec k∈K∙(T.V (FR.e j0)).mulVec k:=
      (Finset.mem_filter.mp (show t∈B by rw [he];simp)).2
    have hV:(T.V (FR.e l')).mulVec k∈K∙(T.V (FR.e j)).mulVec k:=by
      have hh:=same_nonzero_ray _ _ _ (FR.hV j) (FR.hV j0) (hmem j) (Submodule.mem_span_singleton_self _)
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hh) (hmem l')
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hV
    apply hDist
    exact Submodule.mem_span_singleton.mpr ⟨t,by rw [←map_smul,ht]⟩
  have hCard:=Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ B,hProper⟩)
  rw [Finset.card_univ,Fintype.card_fin] at hCard
  exact Nat.le_of_lt_succ hCard

open Classical in
theorem SemiHalfGroupFrame.single_pure_other_directions
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h:T.BrentExact} {eta:Fin 3→K} {z:T.secondZ eta}
    {c:RegularResponseRows h eta z regularSemiPlane rankOneDiagonalUnit} {G:Finset I}
    (FR:SemiHalfGroupFrame c G) (a:Fin 3→K)(ha:a 2=0)(heta:eta≠0)
    (hGen:FixedResponderMomentGeneric T eta a (unitVec 2))
    (l:Fin 2→K) (hLine:∀ j,semiStationLeft a (T.W (FR.e j))∈K∙l)
    (hRank:2≤Module.finrank K (selectorDyadMap (fun j=>semiStationLeft a (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2)))).range)
    (j0:Fin 3) (hPureF:dotProduct c.f ((T.V (FR.e j0)).mulVec (unitVec 2))≠0)
    (hPureG:dotProduct c.g ((T.V (FR.e j0)).mulVec (unitVec 2))=0)
    (hOne:(Finset.univ.filter (fun j:Fin 3=>(T.V (FR.e j)).mulVec (unitVec 2)∈K∙(T.V (FR.e j0)).mulVec (unitVec 2))).card=1)
    (x:Fin 3→K)(hx:x j0≠0)
    (hPure:∀ j,x j≠0→dotProduct c.g ((T.V (FR.e j)).mulVec (unitVec 2))=0∧dotProduct c.f ((T.V (FR.e j)).mulVec (unitVec 2))≠0)
    (hK:semiHalfEval a (selectorDyadMap (fun j=>semiHalfLeft (T.W (FR.e j))) (fun j=>c.project ((T.V (FR.e j)).mulVec (unitVec 2))) x)=0):
    ∃ j1 j2:Fin 3,j1≠j0∧j2≠j0∧(T.V (FR.e j2)).mulVec (unitVec 2)∉K∙(T.V (FR.e j1)).mulVec (unitVec 2):=by
  classical
  let k:=unitVec (K:=K) 2
  let v:=fun j=>(T.V (FR.e j)).mulVec k
  let B:=Finset.univ.filter (fun j:Fin 3=>v j∈K∙v j0)
  have hj0:j0∈B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,Submodule.mem_span_singleton_self _⟩
  have hSingle:B={j0}:=by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj0)
    simp only [Finset.card_singleton]
    exact hOne.le
  have hX(j:Fin 3)(hj:j≠j0):x j=0:=by
    by_contra hn
    obtain ⟨hg,hf⟩:=hPure j hn
    have hProj:c.project (v j)∈K∙c.project (v j0):=by
      refine Submodule.mem_span_singleton.mpr ⟨dotProduct c.f (v j)/dotProduct c.f (v j0),?_⟩
      funext q
      fin_cases q
      · change (_/_)*dotProduct c.f (v j0)=dotProduct c.f (v j)
        exact div_mul_cancel₀ _ (show dotProduct c.f (v j0)≠0 from hPureF)
      · change (_/_)*dotProduct c.g (v j0)=dotProduct c.g (v j)
        rw [hPureG,hg,mul_zero]
    have hLit:=c.projective_lift_of_avoidance heta (v j) (v j0) (hGen.1 (FR.e j) (FR.e j0)) hProj
    have hjB:j∈B:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLit⟩
    rw [hSingle] at hjB
    exact hj (Finset.mem_singleton.mp hjB)
  have hZ:semiStationLeft a (T.W (FR.e j0))=0:=by
    change semiHalfEval a (∑j,x j•Matrix.vecMulVec (semiHalfLeft (T.W (FR.e j))) (c.project (v j)))=0 at hK
    rw [map_sum] at hK
    simp only [map_smul,semiHalfEval_dyad a ha] at hK
    rw [Finset.sum_eq_single j0 (by intro j hj hj0;rw [hX j hj0,zero_smul]) (by simp)] at hK
    have hh:Matrix.vecMulVec (semiStationLeft a (T.W (FR.e j0))) (c.project (v j0))=0:=(smul_eq_zero.mp hK).resolve_left hx
    funext p
    have hE:=congrFun (congrFun hh p) (0:Fin 2)
    change semiStationLeft a (T.W (FR.e j0)) p*dotProduct c.f (v j0)=0 at hE
    exact (mul_eq_zero.mp hE).resolve_right hPureF
  obtain ⟨j1,j2,h1,h2,hDist⟩:=rankTwo_after_zero_dyad l _ _ hLine hRank j0 hZ
  refine ⟨j1,j2,h1,h2,?_⟩
  intro hn
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hn
  apply hDist
  exact Submodule.mem_span_singleton.mpr ⟨t,by rw [←map_smul,ht]⟩

#print axioms SemiHalfGroupFrame.pure_width_le_two
#print axioms SemiHalfGroupFrame.single_pure_other_directions
end M3Atoms
