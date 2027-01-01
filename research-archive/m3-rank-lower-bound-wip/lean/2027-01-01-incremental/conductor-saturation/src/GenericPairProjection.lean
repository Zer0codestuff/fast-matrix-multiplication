import LiteralPairWedge
/-! Simultaneous generic injectivity on every independent literal
matrix pair, and exact transfer from proportional zero-beta restrictions
to proportional column-wedge projections. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor
variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

noncomputable def wedgeEntryPolynomial (A : Matrix (Fin 3) (Fin 3) K) (i : WedgeCoord) :
    MvPolynomial (Fin 3) K :=
  MvPolynomial.X i.1*MvPolynomial.C (A i.2.1 i.2.2)-
  MvPolynomial.X i.2.1*MvPolynomial.C (A i.1 i.2.2)

theorem wedgeEntryPolynomial_eval (A : Matrix (Fin 3) (Fin 3) K) (i : WedgeCoord) (eta : Fin 3→K) :
    MvPolynomial.eval eta (wedgeEntryPolynomial A i)=columnWedge eta A i := by
  simp [wedgeEntryPolynomial,columnWedge]

noncomputable def wedgeMinorPolynomial (A B : Matrix (Fin 3) (Fin 3) K) (i j : WedgeCoord) :
    MvPolynomial (Fin 3) K :=
  wedgeEntryPolynomial A i*wedgeEntryPolynomial B j-wedgeEntryPolynomial A j*wedgeEntryPolynomial B i

theorem wedgeMinorPolynomial_eval (A B : Matrix (Fin 3) (Fin 3) K) (i j : WedgeCoord) (eta : Fin 3→K) :
    MvPolynomial.eval eta (wedgeMinorPolynomial A B i j)=
      columnWedge eta A i*columnWedge eta B j-columnWedge eta A j*columnWedge eta B i := by
  simp [wedgeMinorPolynomial,wedgeEntryPolynomial_eval]

def MatrixPairProjectionGeneric (V : I→Matrix (Fin 3) (Fin 3) K) (eta : Fin 3→K) : Prop :=
  ∀ i j,LinearIndependent K (![V i,V j]:Fin 2→Matrix (Fin 3) (Fin 3) K)→
    LinearIndependent K (![columnWedge eta (V i),columnWedge eta (V j)]:Fin 2→WedgeCoord→K)

theorem matrixPairProjection_open (V : I→Matrix (Fin 3) (Fin 3) K) :
    ∃ p:MvPolynomial (Fin 3) K,p≠0 ∧ ∀ eta,MvPolynomial.eval eta p≠0→MatrixPairProjectionGeneric V eta := by
  classical
  let J := {p:I×I // LinearIndependent K (![V p.1,V p.2]:Fin 2→Matrix (Fin 3) (Fin 3) K)}
  have he (j:J) : ∃ i k:WedgeCoord,wedgeMinorPolynomial (V j.val.1) (V j.val.2) i k≠0 := by
    obtain ⟨p,hp⟩ := independent_pair_some_standard_wedge (V j.val.1) (V j.val.2) j.property
    obtain ⟨i,k,hik⟩ := independent_pair_minor_nonzero _ _ hp
    refine ⟨i,k,?_⟩
    intro hz
    have hh := congrArg (MvPolynomial.eval (Pi.single p (1:K))) hz
    rw [wedgeMinorPolynomial_eval,map_zero] at hh
    exact hik hh
  choose i k h using he
  let f : J→MvPolynomial (Fin 3) K := fun j=>wedgeMinorPolynomial (V j.val.1) (V j.val.2) (i j) (k j)
  obtain ⟨p,hp,hgood⟩ := MMRank.polynomial_open_finset f h
  refine ⟨p,hp,fun eta heta a b hab=>?_⟩
  let j : J := ⟨(a,b),hab⟩
  have hh := hgood eta heta j
  change MvPolynomial.eval eta (wedgeMinorPolynomial (V a) (V b) (i j) (k j))≠0 at hh
  rw [wedgeMinorPolynomial_eval] at hh
  exact pair_minor_nonzero_independent _ _ _ _ hh

theorem MatrixTape.beta_wedge_test (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (eta : Fin 3→K) (i:I) (p r s:Fin 3) :
    T.beta (Matrix.vecMulVec (Pi.single s (1:K))
      (eta p•Pi.single r 1-eta r•Pi.single p 1)) i=columnWedge eta (T.V i) (p,r,s) := by
  change (∑ u,∑ v,(((Pi.single s (1:K) : Fin 3→K) u)*((eta p•Pi.single r 1-eta r•Pi.single p 1 : Fin 3→K) v))*T.V i v u)=_
  simp [columnWedge,Pi.single_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_sub,
    Finset.sum_sub_distrib,mul_comm]

theorem MatrixTape.beta_restriction_proportional_wedge
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta : Fin 3→K)
    (i j:I) (c:K)
    (h:∀ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0→T.beta B i=c*T.beta B j) :
    columnWedge eta (T.V i)=c•columnWedge eta (T.V j) := by
  funext k
  obtain ⟨p,r,s⟩ := k
  let B:=Matrix.vecMulVec (Pi.single s (1:K)) (eta p•Pi.single r 1-eta r•Pi.single p 1)
  have hB : B.mulVec eta=0 := by
    funext u
    simp [B,Matrix.vecMulVec_mulVec,dotProduct_sub,smul_dotProduct,single_one_dotProduct,mul_comm]
  have he := h B hB
  change T.beta (Matrix.vecMulVec (Pi.single s (1:K))
      (eta p•Pi.single r 1-eta r•Pi.single p 1)) i =
    c*T.beta (Matrix.vecMulVec (Pi.single s (1:K))
      (eta p•Pi.single r 1-eta r•Pi.single p 1)) j at he
  rw [T.beta_wedge_test,T.beta_wedge_test] at he
  exact he

theorem MatrixTape.beta_restriction_proportional_literal
    (T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta : Fin 3→K)
    (hgen : MatrixPairProjectionGeneric T.V eta) (i j:I) (hj:T.V j≠0) (c:K)
    (h:∀ B:Matrix (Fin 3) (Fin 3) K,B.mulVec eta=0→T.beta B i=c*T.beta B j) :
    T.V i∈K∙T.V j := by
  by_contra hbad
  have hLI : LinearIndependent K (![T.V j,T.V i]:Fin 2→Matrix (Fin 3) (Fin 3) K) := by
    apply (LinearIndependent.pair_iff' hj).mpr
    intro d he
    exact hbad (Submodule.mem_span_singleton.mpr ⟨d,he⟩)
  have hLI' := hgen j i hLI
  have hVj : columnWedge eta (T.V j)≠0 := hLI'.ne_zero (0:Fin 2)
  exact (LinearIndependent.pair_iff' hVj).mp hLI' c
    (T.beta_restriction_proportional_wedge eta i j c h).symm

#print axioms matrixPairProjection_open
#print axioms MatrixTape.beta_restriction_proportional_literal
end M3Foundation
