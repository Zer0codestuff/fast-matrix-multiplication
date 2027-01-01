import H5LeftNull
import MovingResponseFrame

/-! The two short-kernel shifts and two complementary long
normals generate the entire four-dimensional native normal bank.
The evaluation columns are [u+tv, T2 a(t), T3 a(t)]. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def longNormalBank (r:Fin 7→Fin 3→F):Submodule F (Fin 3×Fin 3→F):=
  (movingHankel5 r).mulVecLin.ker

theorem two_family_complement {X:Type*} [AddCommGroup X] [Module F X] [Module.Finite F X]
    (H:Submodule F X) (hH:Module.finrank F H=4)
    (p:Fin 2→X) (hp:LinearIndependent F p) (hmem:∀j,p j∈H):
    ∃ q:Fin 2→X,(∀j,q j∈H)∧
      Submodule.span F (Set.range p)⊔Submodule.span F (Set.range q)=H := by
  let p':Fin 2→H:=fun j=>⟨p j,hmem j⟩
  have hp':LinearIndependent F p':=by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have he:=congrArg (fun x:H=>x.val) hc
    change ((∑j:Fin 2,c j • p' j):H).val=0 at he
    simp only [Submodule.coe_sum,Submodule.coe_smul,p'] at he
    exact Fintype.linearIndependent_iff.mp hp c he
  let A:=Submodule.span F (Set.range p')
  obtain ⟨B,hB⟩:=Submodule.exists_isCompl A
  have hA:Module.finrank F A=2:=by rw [show A=Submodule.span F (Set.range p') from rfl,finrank_span_eq_card hp',Fintype.card_fin]
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hB.sup_eq_top,hB.inf_eq_bot,finrank_top,finrank_bot,add_zero,hA,hH] at hdim
  have h2:Module.finrank F B=2:=by omega
  let b:=Module.finBasisOfFinrankEq F B h2
  let q:Fin 2→X:=fun j=>(b j).val.val
  have hEq:Submodule.span F (Set.range fun j=>(b j).val)=B:=by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact (b j).property)
    · change Module.finrank F B≤Module.finrank F (Submodule.span F (Set.range (B.subtype ∘ b)))
      rw [finrank_span_eq_card (b.linearIndependent.map' B.subtype (LinearMap.ker_eq_bot.mpr B.subtype_injective)),Fintype.card_fin,h2]
  refine ⟨q,fun j=>(b j).val.property,?_⟩
  have hAp:A.map H.subtype=Submodule.span F (Set.range p):=by rw [Submodule.map_span,←Set.range_comp];rfl
  have hBp:B.map H.subtype=Submodule.span F (Set.range q):=by rw [←hEq,Submodule.map_span,←Set.range_comp];rfl
  rw [←hAp,←hBp,←Submodule.map_sup,hB.sup_eq_top,Submodule.map_top]
  exact H.range_subtype

structure H5RawFrame (r:Fin 7→Fin 3→F) where
  x:ShortKernel r
  hx:x≠0
  hRows:LinearIndependent F (![shortRow r 0 x,shortRow r 1 x]:Fin 2→Fin 3→F)
  Q:Fin 2→(Fin 3×Fin 3→F)
  hQ:∀j,Q j∈longNormalBank r
  hSpan:Submodule.span F (Set.range (![shortToLong 0 x.val,shortToLong 1 x.val]:Fin 2→Fin 3×Fin 3→F))⊔
    Submodule.span F (Set.range Q)=longNormalBank r

theorem rank_five_raw_frame (r:Fin 7→Fin 3→F)
    (hRank:(movingHankel6 r).rank=5)
    (hLong:Module.finrank F (longNormalBank r)=4)
    (hr:∀ v:Fin 3→F,(∀ j:Fin 7,dotProduct (r j) v=0)→v=0)
    (hNo:∀a:Fin 2→F,∀v:Fin 3→F,a≠0→v≠0→shortRuling a v∉ShortKernel r):
    Nonempty (H5RawFrame r) := by
  obtain ⟨x,hx,hxSpan,hRows⟩:=rank_five_short_generator r hRank hNo
  let p:Fin 2→Fin 3×Fin 3→F:=![shortToLong 0 x.val,shortToLong 1 x.val]
  have hp:LinearIndependent F p:=short_shift_pair_independent r hr x hx
  have hmem(j:Fin 2):p j∈longNormalBank r:=by
    fin_cases j <;> exact shortToLong_hankel r _ _ x.property
  obtain ⟨Q,hQ,hSpan⟩:=two_family_complement (longNormalBank r) hLong p hp hmem
  exact ⟨⟨x,hx,hRows,Q,hQ,hSpan⟩⟩

def h5LeadVector {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (t:F):Fin 3→F:=
  shortRow r 0 D.x+t • shortRow r 1 D.x

def h5EvaluationMatrix {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (t:F):MatThree F:=
  Matrix.of fun q j=>(![h5LeadVector D t,evalLong t (D.Q 0),evalLong t (D.Q 1)] j) q

theorem h5_lead_nonzero {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (t:F):
    h5LeadVector D t≠0 := by
  intro hz
  have h:∑j:Fin 2,(![1,t]:Fin 2→F) j •
      (![shortRow r 0 D.x,shortRow r 1 D.x]:Fin 2→Fin 3→F) j=0:=by
    simpa [h5LeadVector,Fin.sum_univ_two] using hz
  have hh:=Fintype.linearIndependent_iff.mp D.hRows _ h 0
  exact one_ne_zero hh

theorem h5_evaluation_matrix_range {r:Fin 7→Fin 3→F} (D:H5RawFrame r) (t:F):
    (h5EvaluationMatrix D t).mulVecLin.range=(longNormalBank r).map (evalLong t) := by
  rw [Matrix.range_mulVecLin,←D.hSpan,Submodule.map_sup,Submodule.map_span,Submodule.map_span]
  rw [←Set.range_comp,←Set.range_comp]
  have hcol(j:Fin 3):(h5EvaluationMatrix D t).col j=
    ![h5LeadVector D t,evalLong t (D.Q 0),evalLong t (D.Q 1)] j:=rfl
  have hp:evalLong t ∘ (![shortToLong 0 D.x.val,shortToLong 1 D.x.val]:Fin 2→Fin 3×Fin 3→F)=
    ![h5LeadVector D t,t • h5LeadVector D t]:=by
    funext j
    fin_cases j
    · exact (short_shift_eval_affine D.x.val t).1
    · exact (short_shift_eval_affine D.x.val t).2
  rw [hp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨j,rfl⟩
    rw [hcol]
    fin_cases j
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨0,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨1,rfl⟩)
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨0,rfl⟩
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro z ⟨j,rfl⟩
      fin_cases j
      · exact Submodule.subset_span ⟨1,rfl⟩
      · exact Submodule.subset_span ⟨2,rfl⟩

theorem h5_evaluation_matrix_rank {r:Fin 7→Fin 3→F} (D:H5RawFrame r)
    (hRank:(movingHankel6 r).rank=5) (hLong:Module.finrank F (longNormalBank r)=4)
    (N:H5LeftNullData r) (t:F):
    (h5EvaluationMatrix D t).rank=if (quinticPoly N.b).eval t=0 then 2 else 3 := by
  rw [←Matrix.finrank_range_mulVecLin,h5_evaluation_matrix_range,←LinearMap.range_domRestrict]
  change Module.finrank F ((evalLong t).domRestrict (movingHankel5 r).mulVecLin.ker).range=_
  rw [rank_five_eval_rank r hRank hLong t,N.hExceptional]

set_option pp.fullNames true
#print axioms two_family_complement
#print axioms rank_five_raw_frame
#print axioms h5_lead_nonzero
#print axioms h5_evaluation_matrix_range
#print axioms h5_evaluation_matrix_rank
end M3Integration
