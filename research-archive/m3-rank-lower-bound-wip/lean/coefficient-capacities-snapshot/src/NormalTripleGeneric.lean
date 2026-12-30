import NormalTripleConductorCount
import RestrictedGenericPolynomial
/-! Simultaneous generic normalization for the codimension-three
nonrectangular residual, with an additional prescribed nonzero
polynomial. This permits rerunning the same stationary argument at a
new generic evaluation without changing physical coefficient support. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem normal_triple_generic_normalized
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrectCol:∀ a:Fin 3→K,a≠0→N≠normalColumnBank a)
    (hrectRow:∀ r:Fin 3→K,r≠0→N≠rowOnlyBank (P:=Fin 3) (K∙r))
    (hI:Fintype.card I≤15) (hU:∀ i,T.U i≠0)
    (p:MvPolynomial (Fin 3) K) (hp:p≠0) :
    ∃ eta u₀:Fin 3→K,∃ c:I→K,
      MvPolynomial.eval eta p≠0∧eta≠0∧Disjoint N (normalColumnBank eta)∧
      MMRank.MatrixDirectionGeneric T.U eta∧
      (∀ i,c i≠0)∧(∀ i,(T.rescaleU c).maskLin eta u₀ i=1)∧
      (T.rescaleU c).RestrictedExact (normalTests N)∧
      (∀ u:Fin 3→K,u≠0→∀ B∈normalTests N,
          (∀ i,(T.rescaleU c).maskLin eta u i*(T.rescaleU c).beta B i=0)→B=0)∧
      Function.Injective (T.rescaleU c).gammaLin∧
      Fintype.card I=15∧Module.finrank K ((T.rescaleU c).normalConductorZ N eta)=0∧
      6≤Module.finrank K ((T.rescaleU c).conductorD eta)∧
      Module.finrank K ((T.rescaleU c).conductorD eta)≤Module.finrank K ((T.rescaleU c).conductorE eta)∧
      Module.finrank K ((T.rescaleU c).conductorE eta)≤7 := by
  classical
  obtain ⟨H,hH,hcol⟩:=normal_triple_column_guard N hN hrectRow
  obtain ⟨L,hL,hleft⟩:=normal_triple_left_kernel_guard N hN hrectCol
  obtain ⟨g,hg,hgen⟩:=polynomial_open_matrixDirectionGeneric T.U
  let A:Sum (Fin 3) Unit→Submodule K (Fin 3→K):=Sum.elim H (fun _=>L)
  have hA(i:Sum (Fin 3) Unit):A i≠⊤:=by
    cases i with
    | inl j=>exact hH j
    | inr j=>exact hL
  obtain ⟨eta,u₀,c,hpg,heta,_,hc,hR,h1,hnz⟩:=h.exists_normalized_mask_polynomial hU A hA (p*g) (mul_ne_zero hp hg)
  have he: MvPolynomial.eval eta p*MvPolynomial.eval eta g≠0:=by simpa using hpg
  have hpη:MvPolynomial.eval eta p≠0:=fun hz=>he (by rw [hz,zero_mul])
  have hgη:MvPolynomial.eval eta g≠0:=fun hz=>he (by rw [hz,mul_zero])
  obtain ⟨heta0,hetaN⟩:=hcol eta (fun j=>heta (Sum.inl j))
  have hleft':∀ s:Fin 3→K,(∀ C∈N,Matrix.vecMul s C=0)→dotProduct s eta=0→s=0:=
    hleft eta (heta (Sum.inr ()))
  let R:=T.rescaleU c
  have hOne:1∈R.maskSpace eta:=⟨u₀,funext h1⟩
  have hi:=normal_triple_gamma_injective hR hN hrectRow
  have hdim:=normal_triple_conductor_dimensions hR hN hrectCol hrectRow hI eta heta0 hetaN hleft' hOne hnz
  exact ⟨eta,u₀,c,hpη,heta0,hetaN,hgen eta hgη,hc,h1,hR,hnz,hi,hdim⟩

#print axioms normal_triple_generic_normalized
end M3Foundation
