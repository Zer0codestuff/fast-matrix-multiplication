import BR09ZeroNativePack
import BZeroNativeGuardsPack
import BR09ThinAssignedPack


/- SOURCE R09LiteralRlarge.lean -/
namespace M3Graph.R09Loc
open M3R09Linear M3MixedLaurent
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [M3R09Linear.LinearCertificate]

theorem transformedRactive {x:Fin 3→K} (D:LiteralChart x) (t:Fin 3) (i:Fin 9):
    i∈bankSupp (testCode (basisResidualBank D t) testR)↔
      ¬(D.bank t (unknownLabel i) 3=0∧D.bank t (unknownLabel i) 6=0):=by
  constructor
  · intro hi hz
    obtain ⟨_,⟨v,hv,rfl⟩,hvi⟩:=(mem_bankSupp _ i).mp hi
    obtain ⟨h1,h2,h4,h5⟩:=(mem_testR v).mp hv
    apply hvi
    change (∑j:Fin 6,basisResidualBank D t i j*v j)=0
    simp [Fin.sum_univ_succ,basisResidualBank,basisAction,rawResidualBank,hz.1,hz.2,h1,h2,h4,h5]
  · intro hn
    by_cases h0:D.bank t (unknownLabel i) 3=0
    · have h3:D.bank t (unknownLabel i) 6≠0:=fun he=>hn ⟨h0,he⟩
      apply (mem_bankSupp _ i).mpr
      refine ⟨testEval (basisResidualBank D t) (e6 0),⟨e6 0,e6_mem_testR 0 (Or.inl rfl),rfl⟩,?_⟩
      rw [eval_basis_test]
      simpa [basisResidualBank,basisAction,rawResidualBank,h0] using h3
    · apply (mem_bankSupp _ i).mpr
      refine ⟨testEval (basisResidualBank D t) (e6 3),⟨e6 3,e6_mem_testR 3 (Or.inr rfl),rfl⟩,?_⟩
      rw [eval_basis_test]
      simpa [basisResidualBank,basisAction,rawResidualBank] using h0

theorem transformedRlarge (x:Fin 3→K) (hx:∀i,x i≠0) (mixed:Bool)
    (D:LiteralChart (terminalBase mixed x))
    (hY:(![actualZ D 47,actualZ D 192,actualZ D 202]:Fin 3→K)=terminalShear mixed x)
    (t:Fin 3) (ht:mixed=false∨t≠1):6≤(bankSupp (testCode (basisResidualBank D t) testR)).card:=by
  classical
  let Z:Finset (Fin 9):=Finset.univ.filter fun i=>D.bank t (unknownLabel i) 3=0∧D.bank t (unknownLabel i) 6=0
  have he:(bankSupp (testCode (basisResidualBank D t) testR))ᶜ=Z:=by
    ext i;simp [Z,Finset.mem_compl,transformedRactive]
  have hcard:Z.card=residualRzeroCount D t:=by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    rfl
  have hle:=terminal_residual_Rzero_le3 x hx mixed D hY t ht
  rw [←hcard,←he,Finset.card_compl] at hle
  simp at hle
  omega

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.transformedRlarge
