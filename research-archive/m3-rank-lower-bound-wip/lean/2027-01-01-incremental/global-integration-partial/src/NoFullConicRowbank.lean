import CubicNormalCurve
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! A five-dimensional physical test space satisfying the actual
normal response determinant guard cannot contain a full native
rowpoint bank. Complement by two matrices and use the cross curve. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem subspace_completion_pair (R E:Submodule K (MatThree K))
    (hRE:R≤E) (hR:Module.finrank K R=3) (hE:Module.finrank K E=5) :
    ∃ C:Fin 2→MatThree K,R⊔Submodule.span K (Set.range C)=E := by
  classical
  let R':Submodule K E:=R.comap E.subtype
  have hRmap:R'.map E.subtype=R := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      exact ⟨⟨x,hRE hx⟩,hx,rfl⟩
  have hr':Module.finrank K R'=3 := by
    have he:Module.finrank K R'=Module.finrank K (R'.map E.subtype):=
      (Submodule.equivMapOfInjective E.subtype E.subtype_injective R').finrank_eq
    rw [hRmap,hR] at he
    exact he
  obtain ⟨L,hL⟩:=Submodule.exists_isCompl R'
  have hL2:Module.finrank K L=2 := by
    have h:=Submodule.finrank_add_eq_of_isCompl hL
    rw [hr',hE] at h
    omega
  letI : Module.Free K L := Module.Free.of_divisionRing K L
  letI : Module.Finite K L := Module.finite_of_finrank_pos (by rw [hL2];decide)
  let B:=Module.finBasisOfFinrankEq K L hL2
  let C:Fin 2→MatThree K:=fun i=>((B i).val:E).val
  have hspan:Submodule.span K (Set.range C)=L.map E.subtype := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨(B i).val,(B i).property,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      let v:L:=⟨z,hz⟩
      have he:=B.sum_repr v
      have hh:=congrArg (fun x:L=>((x.val:E).val:MatThree K)) he
      change (∑ i:Fin 2, B.repr v i • C i)=z.val at hh
      change z.val∈Submodule.span K (Set.range C)
      rw [←hh]
      exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))
  refine ⟨C,?_⟩
  rw [hspan,←hRmap,←Submodule.map_sup,hL.sup_eq_top,Submodule.map_top,Submodule.range_subtype]

theorem normalGuard_no_full_rowbank
    (E:Submodule K (MatThree K)) (he:Module.finrank K E=5)
    (F:MatThree K→ₗ[K] Matrix (Fin 2) (Fin 2) K) (hF:normalDetGuard (frobNormalBank E) F)
    (r:Fin 3→K) (hr:r≠0) (hfull:∀ a:Fin 3→K,Matrix.vecMulVec a r∈E) : False := by
  classical
  let R:Submodule K (MatThree K):=(commonRightLin r).range
  have hRE:R≤E:=by rintro _ ⟨a,rfl⟩;exact hfull a
  have hR:Module.finrank K R=3 := by
    rw [←(LinearEquiv.ofInjective (commonRightLin r) (commonRightLin_injective r hr)).finrank_eq]
    simp [Module.finrank_fintype_fun_eq_card]
  obtain ⟨C,hC⟩:=subspace_completion_pair R E hRE hR he
  let V:=laneAnnihilator (K∙r)
  have hV:Module.finrank K V=2 := by
    have h:=laneAnnihilator_finrank (K∙r)
    rw [finrank_span_singleton hr,Fintype.card_fin] at h
    change Module.finrank K V+1=3 at h
    omega
  letI : Module.Free K V:=Module.Free.of_divisionRing K V
  letI : Module.Finite K V:=Module.finite_of_finrank_pos (by rw [hV];decide)
  let B:=Module.finBasisOfFinrankEq K V hV
  let x:Fin 3→K:=(B 0).val
  let y:Fin 3→K:=(B 1).val
  have hy:y≠0:=fun e=>B.ne_zero 1 (Subtype.ext e)
  have hxy(t:K):x+t • y≠0 := by
    intro hz
    have he':B 0+t • B 1=0:=Subtype.ext hz
    have hsum:∑ i:Fin 2,(![1,t]:Fin 2→K) i • B i=0 := by
      simpa [Fin.sum_univ_two] using he'
    have heq:=Fintype.linearIndependent_iff.mp B.linearIndependent _ hsum 0
    exact one_ne_zero heq
  have hdot(z:Fin 3→K)(hz:z∈V):dotProduct r z=0 := by
    have hh:= (Submodule.mem_dualAnnihilator (dotLin z)).mp hz r (Submodule.mem_span_singleton_self r)
    exact (dotProduct_comm _ _).trans hh
  have hRm(z:Fin 3→K)(hz:z∈V):R.map (rightApply z)=⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨M,⟨a,rfl⟩,rfl⟩
    change (Matrix.vecMulVec a r).mulVec z=0
    rw [Matrix.vecMulVec_mulVec,hdot z hz]
    simp
  have hspan(z:Fin 3→K)(hz:z∈V):E.map (rightApply z)=
      Submodule.span K (Set.range fun i=> (C i).mulVec z) := by
    rw [←hC,Submodule.map_sup,hRm z hz,bot_sup_eq,Submodule.map_span,←Set.range_comp]
    rfl
  have hPair(z:Fin 3→K)(hzV:z∈V)(hz:z≠0):
      LinearIndependent K (![ (C 0).mulVec z,(C 1).mulVec z]:Fin 2→Fin 3→K) := by
    have h:=normalDetGuard_eval_rank_ge_two E F hF z hz
    rw [hspan z hzV] at h
    apply linearIndependent_iff_card_le_finrank_span.mpr
    have he':(![(C 0).mulVec z,(C 1).mulVec z]:Fin 2→Fin 3→K)=fun i=>(C i).mulVec z := by
      funext i;fin_cases i <;> rfl
    rw [he',Fintype.card_fin]
    exact h
  have hN(z:Fin 3→K)(hz:z∈V):
      Matrix.vecMulVec (crossProduct ((C 0).mulVec z) ((C 1).mulVec z)) z∈frobNormalBank E := by
    let w:=crossProduct ((C 0).mulVec z) ((C 1).mulVec z)
    apply (outer_frobNormal_iff E w z).mpr
    intro D hD
    have hD':D.mulVec z∈Submodule.span K (Set.range fun i=>(C i).mulVec z) := by
      rw [←hspan z hz]
      exact ⟨D,hD,rfl⟩
    have hker:Submodule.span K (Set.range fun i=>(C i).mulVec z)≤(dotLin w).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      change dotProduct w ((C i).mulVec z)=0
      rw [dotProduct_comm]
      fin_cases i
      · exact dot_self_cross _ _
      · exact dot_cross_self _ _
    exact LinearMap.mem_ker.mp (hker hD')
  apply cubic_normal_line_forbidden E F hF (C 0) (C 1) x y hy hxy
  · intro z hz
    rcases hz with rfl|⟨t,rfl⟩
    · exact hPair y (B 1).property hy
    · exact hPair _ (V.add_mem (B 0).property (V.smul_mem t (B 1).property)) (hxy t)
  · intro z hz
    rcases hz with rfl|⟨t,rfl⟩
    · exact hN y (B 1).property
    · exact hN _ (V.add_mem (B 0).property (V.smul_mem t (B 1).property))

#print axioms subspace_completion_pair
#print axioms normalGuard_no_full_rowbank
end M3Integration
