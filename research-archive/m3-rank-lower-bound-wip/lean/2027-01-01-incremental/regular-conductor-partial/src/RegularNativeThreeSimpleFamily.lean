import RegularSimpleHeldSubtotal
import PartialNativeBounds
/-! Native three-test compression by an arbitrary small family of
simple held subtotals. Test-coordinate weights are interpolated as
literal W factors; the resulting tape is required to be exact only
on the three-dimensional native test space. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3Pointcap
variable {K I F:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I] [Fintype F]

theorem native_three_simple_family_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (H:Finset I) (C:Fin 3→Matrix (Fin 3) (Fin 3) K) (hLI:LinearIndependent K C)
    (X Y:F→Matrix (Fin 3) (Fin 3) K) (w:Fin 3→F→K)
    (hSub:∀ p B,(∑ i∈Hᶜ,(T.beta B i*T.gamma (C p) i)•T.U i)=
      ∑ j:F,(tracePairLin B (Y j)*w p j)•X j):9≤H.card+Fintype.card F:=by
  classical
  have hW(j:F):∃ W:Matrix (Fin 3) (Fin 3) K,∀ p:Fin 3,tracePairLin (C p) W=w p j:=by
    obtain ⟨L,hL⟩:=linear_interpolate hLI (fun p:Fin 3=>w p j)
    obtain ⟨W,hW⟩:=traceDualMap_surjective L
    refine ⟨W,fun p=>?_⟩
    rw [tracePairLin_symm]
    exact (congrArg (fun M:Module.Dual K (Matrix (Fin 3) (Fin 3) K)=>M (C p)) hW).trans (hL p)
  choose W hW using hW
  let T':MatrixTape K (Fin 3) (Fin 3) (Fin 3) (H⊕F):=
    ⟨Sum.elim (fun i:H=>T.U i.val) X,Sum.elim (fun i:H=>T.V i.val) Y,Sum.elim (fun i:H=>T.W i.val) W⟩
  have hExactBasis(p:Fin 3)(B:Matrix (Fin 3) (Fin 3) K):
      ∑ i,(T'.beta B i*T'.gamma (C p) i)•T'.U i=C p*B:=by
    rw [Fintype.sum_sum_type]
    change (∑ i:H,(T.beta B i.val*T.gamma (C p) i.val)•T.U i.val)+
      (∑ j:F,(tracePairLin B (Y j)*tracePairLin (C p) (W j))•X j)=C p*B
    rw [←Finset.sum_subtype H (fun _=>Iff.rfl) (fun i:I=>(T.beta B i*T.gamma (C p) i)•T.U i)]
    simp_rw [hW,←hSub]
    rw [Finset.sum_add_sum_compl]
    exact h.mul_cycleCB (C p) B
  let E:=Submodule.span K (Set.range C)
  have hE:nativeThirdExact T' E:=by
    intro D hD B
    have hl:∃ x:Fin 3→K,∑ j,x j•C j=D:=by
      have hm:D∈(bankMap (K:=K) C).range:=by rw [bankMap_range];exact hD
      exact hm
    obtain ⟨x,rfl⟩:=hl
    change (∑ i,(T'.beta B i*T'.gammaLin (∑ j,x j•C j) i)•T'.U i)=(∑ j,x j•C j)*B
    rw [map_sum,Matrix.sum_mul]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_smul,Matrix.smul_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←hExactBasis j B,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul]
    congr 1
    change T'.beta B i * (x j * T'.gamma (C j) i) = x j * (T'.beta B i * T'.gamma (C j) i)
    ring
  have he3:Module.finrank K E=3:=by rw [finrank_span_eq_card hLI,Fintype.card_fin]
  have hb:=native_three_partial (T:=T') (by simp) (by simp) Finset.univ E hE (by simp [supported]) he3
  rw [Finset.card_univ,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] at hb
  exact hb

#print axioms native_three_simple_family_bound
end M3Atoms
