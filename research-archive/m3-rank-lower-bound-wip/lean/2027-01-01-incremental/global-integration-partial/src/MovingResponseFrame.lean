import MovingResponseGeometry
import QuadraticNormalGuard

/-! A common linear 2×2 response matrix on the four-dimensional
normal bank. The same two column maps span every projected literal
response. At any nonzero rank-one normal the matrix is invertible.
Zero/one-dimensional total response spaces are padded, not assumed
away. The determinant guard works over an algebraic closure as well. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms Module
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem two_padded_spanning_vectors {X:Type*} [AddCommGroup X] [Module F X] [Module.Finite F X]
    (R:Submodule F X) (hR:Module.finrank F R≤2):
    ∃ b:Fin 2→X,Submodule.span F (Set.range b)=R := by
  let d:=Module.finrank F R
  let B:=Module.finBasisOfFinrankEq F R (rfl:Module.finrank F R=d)
  let b:Fin 2→X:=fun j=>if h:j.val<d then (B ⟨j.val,h⟩).val else 0
  refine ⟨b,le_antisymm ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    by_cases hj:j.val<d
    · simpa [b,hj] using (B ⟨j.val,hj⟩).property
    · simp [b,hj]
  · intro x hx
    let x':R:=⟨x,hx⟩
    have hh:∑ j:Fin d,B.repr x' j • (B j).val=x:=by
      have hh:=congrArg (fun y:R=>y.val) (B.sum_repr x')
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using hh
    rw [←hh]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨Fin.castLE hR j,?_⟩
    simp [b,j.isLt]

def normalPairFrame {d:Nat} (N:Submodule F (MatThree F)) (B:Basis (Fin d) F N)
    (b:Fin 2→Fin d×Fin 2→F) : N→ₗ[F]Matrix (Fin 2) (Fin 2) F where
  toFun X i j:=responseAtNormal N B X (b j) i
  map_add' X Y:=by
    ext i j
    change responseAtNormal N B (X+Y) (b j) i=
      responseAtNormal N B X (b j) i+responseAtNormal N B Y (b j) i
    simp [responseAtNormal,map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c X:=by
    ext i j
    change responseAtNormal N B (c • X) (b j) i=c*responseAtNormal N B X (b j) i
    simp [responseAtNormal,map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem moving_response_frame_exists
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (hi:Fintype.card I=21) (eta:Fin 3→F) (heta:eta≠0)
    (E:Submodule F (MatThree F)) (hE:E≤T.physicalE eta) (he:Module.finrank F E=5)
    (N:Submodule F (MatThree F)) (hN:∀ X∈N,∀ C∈E,tracePairLin C X=0)
    {d:Nat} (B:Basis (Fin d) F N) (probe:Fin 2→Fin 3→F)
    (hProbe:∀ j,dotProduct (probe j) eta=0) (hProbeI:LinearIndependent F probe)
    (hgen:∀ u:Fin 3→F,u≠0→∀ C:MatThree F,(∀ i,T.maskLin eta u i*T.beta C i=0)→C=0):
    ∃ b:Fin 2→Fin d×Fin 2→F,
      Submodule.span F (Set.range b)=Submodule.span F (Set.range (responseColumn T eta N B probe)) ∧
      ∀ X:N,∀ u s:Fin 3→F,u≠0→s≠0→X.val=Matrix.vecMulVec s u→
        (normalPairFrame N B b X).det≠0 := by
  let R:=Submodule.span F (Set.range (responseColumn T eta N B probe))
  have hR:Module.finrank F R≤2:=moving_response_column_cap T h hi eta heta E hE he N hN B probe hProbe
  obtain ⟨b,hb⟩:=two_padded_spanning_vectors R hR
  refine ⟨b,hb,?_⟩
  intro X u s hu hs hX
  have hh:=rankone_responseAtNormal_full T eta N B probe hProbeI hgen X u s hu hs hX
  change R.map (responseAtNormal N B X)=⊤ at hh
  rw [←hb,Submodule.map_span,←Set.range_comp] at hh
  let M:=normalPairFrame N B b X
  have heq:M.col=responseAtNormal N B X ∘ b:=rfl
  rw [←heq] at hh
  have hRank:M.rank=2:=by
    rw [←Matrix.finrank_span_range_col,hh,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  intro hz
  obtain ⟨v,hv,hv0⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hdim:=M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have hbot:M.mulVecLin.ker=⊥:=Submodule.finrank_eq_zero.mp (by omega)
  have heker:v∈M.mulVecLin.ker:=LinearMap.mem_ker.mpr hv0
  rw [hbot,Submodule.mem_bot] at heker
  exact hv heker

set_option pp.fullNames true
#print axioms two_padded_spanning_vectors
#print axioms normalPairFrame
#print axioms moving_response_frame_exists
end M3Integration
