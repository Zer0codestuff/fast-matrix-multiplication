import SymbolicSupportDichotomy

/-! Any further field extension, including the algebraic closure
used for rank-one normal geometry, has the same exact zero-free
mask/native held-beta product. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial Module
variable {K I L:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [Field L]

theorem betaRows_mulVec_all (T:MatrixTape L (Fin 3) (Fin 3) (Fin 3) I) (J:Finset I)
    (x:Fin 3×Fin 3→L) (i:↥J) :
    (betaRows T J).mulVec x i=T.beta (Matrix.of fun s q=>x (s,q)) i.val := by
  simp [betaRows,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,MatrixTape.beta,MatrixTape.gamma,MatrixTape.rotate,mul_comm]

theorem symbolic_support_zeroFree_extension
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hAtoms:(cAtoms T).card≤1) (e:SourceField K→+*L)
    (u:Fin 3→L) (B:MatThree L) (hu:u≠0)
    (hzero:∀ i,((symbolicTape T).map e).maskLin (fun p=>e (symbolicSource K p)) u i*
      ((symbolicTape T).map e).beta B i=0) :
    B=0 := by
  let T':= (symbolicTape T).map e
  let eta:Fin 3→L:=fun p=>e (symbolicSource K p)
  let J:Finset I:=Finset.univ.filter (fun i=>T'.maskLin eta u i≠0)
  have hJ(i:I):i∈J↔T'.maskLin eta u i≠0:=by simp [J]
  have hV:(betaRows T J).map (e.comp (sourceEmbedding K))=betaRows T' J:=by
    rfl
  have hU:(symbolicMatrix (maskRowsPoly T (Finset.univ\J))).map e=
      Matrix.of (fun (i:↥(Finset.univ\J)) (p:Fin 3)=>(T'.U i.val).mulVec eta p) := by
    ext i p
    have hh:=physicalMaskPolynomial_symbolic T i.val p
    change e (algebraMap (MvPolynomial (Fin 3) K) (SourceField K) (physicalMaskPolynomial T i.val p))=_
    rw [hh,physicalMaskPolynomial_eval]
    simp [T',eta,MatrixTape.map,Matrix.mulVec,dotProduct,map_sum,map_mul]
  rcases symbolic_support_dichotomy hm hi hAtoms J with hB|hM
  · have hB':Function.Injective (betaRows T' J).mulVecLin:=by
      rw [←hV]
      exact matrix_map_mulVecLin_injective _ _ hB
    let x:Fin 3×Fin 3→L:=fun a=>B a.1 a.2
    have hx:(betaRows T' J).mulVecLin x=0:=by
      funext i
      rw [Matrix.mulVecLin_apply,betaRows_mulVec_all]
      have hB0:(Matrix.of fun s q=>x (s,q))=B:=by ext s q;rfl
      rw [hB0]
      exact (mul_eq_zero.mp (hzero i.val)).resolve_left ((hJ i.val).mp i.property)
    have hx0:=hB' (hx.trans (map_zero (betaRows T' J).mulVecLin).symm)
    ext p q
    exact congrFun hx0 (p,q)
  · have hM':Function.Injective ((symbolicMatrix (maskRowsPoly T (Finset.univ\J))).map e).mulVecLin:=
      matrix_map_mulVecLin_injective e _ hM
    have hz:((symbolicMatrix (maskRowsPoly T (Finset.univ\J))).map e).mulVecLin u=0:=by
      rw [hU]
      funext i
      change dotProduct ((T'.U i.val).mulVec eta) u=0
      rw [dotProduct_comm,←T'.maskLin_dot]
      have hh: i.val∉J:=(Finset.mem_sdiff.mp i.property).2
      by_contra hn
      exact hh ((hJ i.val).mpr hn)
    exact False.elim (hu (hM' (hz.trans (map_zero _).symm)))

set_option pp.fullNames true
#print axioms symbolic_support_zeroFree_extension
end M3Integration
