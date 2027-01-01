import EvalPlaneCommonImage
import MatrixLLD
import TraceAnnihilator
import NativeBank
/-! If every evaluation of a matrix subspace has rank at most one,
then the literal matrix space has dimension at most three. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Native
variable {K : Type*} [Field K]

theorem evalLine_pair_cross (L:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (x:Fin 3→K) (h:Module.finrank K (evalOn L x).range≤1)
    (A B:L) (p r:Fin 3) :
    A.val.mulVec x p*B.val.mulVec x r=A.val.mulVec x r*B.val.mulVec x p := by
  let a:=A.val.mulVec x
  let b:=B.val.mulVec x
  change a p*b r=a r*b p
  by_cases ha:a=0
  · simp [ha]
  · have ham:a∈(evalOn L x).range:=⟨A,rfl⟩
    have hbm:b∈(evalOn L x).range:=⟨B,rfl⟩
    have he:K∙a=(evalOn L x).range := Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ham) (by rwa [finrank_span_singleton ha])
    rw [← he] at hbm
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hbm
    rw [←hc]
    simp [Pi.smul_apply,smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

theorem evalLine_literal_finrank_le_three
    (L:Submodule K (Matrix (Fin 3) (Fin 3) K))
    (h:∀ x:Fin 3→K,Module.finrank K (evalOn L x).range≤1) : Module.finrank K L≤3 := by
  classical
  by_cases hL:L=⊥
  · rw [hL,finrank_bot];omega
  obtain ⟨X,hX,hX0⟩ := (Submodule.ne_bot_iff _).mp hL
  by_cases hlarge : ∃ U∈L,2≤(U:Matrix (Fin 3) (Fin 3) K).rank
  · obtain ⟨U,hU,hUr⟩:=hlarge
    have hle:L≤K∙U := by
      intro V hV
      obtain ⟨c,hc⟩ := matrix_proportional_of_pointwise_cross U V hUr
        (fun x p r=>evalLine_pair_cross L x (h x) ⟨U,hU⟩ ⟨V,hV⟩ p r)
      exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
    have hU0:U≠0 := by intro hz; rw [hz,Matrix.rank_zero] at hUr; omega
    have hd := Submodule.finrank_mono hle
    rw [finrank_span_singleton hU0] at hd
    omega
  · have hXr:X.rank≤1 := by by_contra hbad; exact hlarge ⟨X,hX,by omega⟩
    obtain ⟨a,b,ha,hb,hfac⟩:=exists_nonzero_outer_of_rank_le_one X hX0 hXr
    have hx (x:Fin 3→K) : X.mulVec x=dotProduct b x•a := by rw [hfac,Matrix.vecMulVec_mulVec];ext p;simp [Pi.smul_apply,op_smul_eq_mul,smul_eq_mul,mul_comm]
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hb
    let x0 : Fin 3→K := Pi.single q (1:K)
    have hx0:X.mulVec x0≠0 := by rw [hx];simp [x0,dotProduct_single,hq,ha]
    have hcol (V:Matrix (Fin 3) (Fin 3) K) (hV:V∈L) (x:Fin 3→K) (hx':X.mulVec x≠0) :
        V.mulVec x∈K∙a := by
      obtain ⟨c,hc⟩ := M3Pointcap.proportional_of_cross hx'
        (fun p r=>evalLine_pair_cross L x (h x) ⟨X,hX⟩ ⟨V,hV⟩ p r)
      refine Submodule.mem_span_singleton.mpr ⟨c*dotProduct b x,?_⟩
      have he:V.mulVec x=c•X.mulVec x:=funext hc
      rw [he,hx,smul_smul]
    have hAll (V:Matrix (Fin 3) (Fin 3) K) (hV:V∈L) (x:Fin 3→K):V.mulVec x∈K∙a := by
      by_cases he:X.mulVec x=0
      · have hh:X.mulVec (x+x0)≠0:=by rwa [Matrix.mulVec_add,he,zero_add]
        have h1:=hcol V hV (x+x0) hh
        have h2:=hcol V hV x0 hx0
        have h3:V.mulVec x=V.mulVec (x+x0)-V.mulVec x0:=by rw [Matrix.mulVec_add,add_sub_cancel_right]
        rw [h3]; exact Submodule.sub_mem _ h1 h2
      · exact hcol V hV x he
    have hle:L≤columnBank (Q:=Fin 3) (K∙a) := by
      intro V hV q
      change V.col q ∈ K∙a
      simpa only [Matrix.mulVec_single_one] using hAll V hV (Pi.single q 1)
    have hdim:=Submodule.finrank_mono hle
    rw [columnBank_finrank,finrank_span_singleton ha,Fintype.card_fin,mul_one] at hdim
    exact hdim

#print axioms evalLine_literal_finrank_le_three
end M3Foundation
