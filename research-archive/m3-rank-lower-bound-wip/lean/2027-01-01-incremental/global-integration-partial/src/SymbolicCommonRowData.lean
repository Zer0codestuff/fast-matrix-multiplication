import SymbolicCommonSymmetry
import SymbolicNoQuadratic
import SymbolicInactiveBank
import TangentGaugeNoQuad

/-! The fixed generic polynomial conductor basis yields an exact
common-row symbolic response, its physical first test bank, and
the normalized first-column gauge. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_commonRow_rep_data
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (ht:P.t=1) (he:5≤P.e) (k:Fin P.t) :
    ∃ (f:Fin 3→SourceField K) (L:MatThree (SourceField K)) (z:I→SourceField K),
      f≠0∧L.det≠0∧dotProduct f (symbolicSource K)=0∧
      (∀ u i,(symbolicTape T).beta (Matrix.vecMulVec (L.mulVec u) f) i=
        (symbolicTape T).maskLin (symbolicSource K) u i*z i) := by
  obtain ⟨f,L,hf,hL,hform⟩:=P.rational_e5_common_row hm hi hAtoms ht he k
  let y:ResponseUnknown I→SourceField K:=fun j=>algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (P.secondPoly k j)
  let z:=secondWord y
  have hh:=symbolic_second_rep_of_poly T (P.secondPoly k) (P.secondNull k)
  change (∀ p i,(symbolicTape T).beta (secondBank y p) i=((symbolicTape T).U i).mulVec (symbolicSource K) p*z i)∧
      (∀ p,(secondBank y p).mulVec (symbolicSource K)=0) at hh
  have hBank(p:Fin 3):secondBank y p=Matrix.vecMulVec (L.col p) f:=by
    ext s q
    exact hform p s q
  have hfe:dotProduct f (symbolicSource K)=0:=by
    by_contra hn
    have hzero:∀ p,L.col p=0 := by
      intro p
      have hh0:=hh.2 p
      rw [hBank,Matrix.vecMulVec_mulVec,op_smul_eq_smul] at hh0
      exact (smul_eq_zero.mp hh0).resolve_left hn
    have hL0:L=0:=by ext s p;exact congrFun (hzero p) s
    exact hL (by simp [hL0])
  refine ⟨f,L,z,hf,hL,hfe,?_⟩
  intro u i
  have hsum:Matrix.vecMulVec (L.mulVec u) f=∑ p:Fin 3,u p • secondBank y p:=by
    ext s q
    simp only [Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,hBank,Matrix.col,smul_eq_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.transpose_apply]
    ring
  rw [hsum,←MatrixTape.betaLin_apply,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.betaLin_apply,hh.1]
  rw [(symbolicTape T).maskLin_dot,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem symbolic_firstBank_common_row_symmetry
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (h:T.BrentExact) (f:Fin 3→SourceField K) (L:MatThree (SourceField K)) (z:I→SourceField K)
    (hf:f≠0)
    (hB:∀ u i,(symbolicTape T).beta (Matrix.vecMulVec (L.mulVec u) f) i=
        (symbolicTape T).maskLin (symbolicSource K) u i*z i) :
    ∀ C∈symbolicFirstBank P,(C*L).transpose=C*L := by
  let F:=SourceField K
  let T':=symbolicTape T
  let eta:=symbolicSource K
  have heta:=symbolicSource_ne_zero K
  let A:MatThree F→ₗ[F]MatThree F:={
    toFun:=fun C=>(C*L).transpose-C*L
    map_add':=by intro C D;rw [Matrix.add_mul,Matrix.transpose_add];abel
    map_smul':=by intro c C;rw [Matrix.smul_mul,Matrix.transpose_smul,smul_sub];rfl }
  have hle:symbolicFirstBank P≤A.ker:=by
    apply Submodule.span_le.mpr
    rintro C ⟨⟨p,k⟩,rfl⟩
    let d:=secondWord (symbolicFirstCoordinates P k)
    let C':(Fin 3→F)→MatThree F:=fun u=>∑ j:Fin 3,u j • symbolicFirstTests P k j
    have hC':∀ u i,T'.gamma (C' u) i=T'.maskLin eta u i*d i:=by
      intro u i
      rw [show C' u=∑ j:Fin 3,u j • symbolicFirstTests P k j from rfl,←MatrixTape.gammaLin_apply,map_sum]
      simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply]
      have hrep(p:Fin 3):T'.gamma (symbolicFirstTests P k p) i=(T'.U i).mulVec eta p*d i:=
        symbolic_first_rep_of_poly T (P.firstPoly k) (P.firstNull k) p i
      simp only [hrep]
      rw [T'.maskLin_dot,dotProduct,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have he:=native_common_row_symmetry T' (symbolicTape_exact h) eta heta d z C' hC' L f hf hB
      (Pi.single p 1)
    have hCp:C' (Pi.single p 1)=symbolicFirstTests P k p:=by simp [C',Pi.single_apply,ite_smul]
    rw [hCp] at he
    apply LinearMap.mem_ker.mpr
    change (symbolicFirstTests P k p*L).transpose-symbolicFirstTests P k p*L=0
    rw [he,sub_self]
  intro C hC
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hC))

set_option pp.fullNames true
#print axioms symbolic_commonRow_rep_data
#print axioms symbolic_firstBank_common_row_symmetry
end M3Integration
