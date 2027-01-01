import HinvSegreKernelVariation
import HinvPlaneConstantRank

/-! The smooth quadric constant-rank case, with explicit Segre
pullback, primitive bi-homogeneous kernel and ruling variation. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

def segreParam : Fin 4→MvPolynomial (Fin 4) F :=
  ![X 0*X 2,X 0*X 3,X 1*X 2,X 1*X 3]

theorem segreParam_weightA (i:Fin 4):
    (segreParam (F:=F) i).IsWeightedHomogeneous segreWeightA 1 := by
  have h0:(X (0:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightA 1:=by simpa [segreWeightA] using (isWeightedHomogeneous_X (R:=F) segreWeightA 0)
  have h1:(X (1:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightA 1:=by simpa [segreWeightA] using (isWeightedHomogeneous_X (R:=F) segreWeightA 1)
  have h2:(X (2:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightA 0:=by simpa [segreWeightA] using (isWeightedHomogeneous_X (R:=F) segreWeightA 2)
  have h3:(X (3:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightA 0:=by simpa [segreWeightA] using (isWeightedHomogeneous_X (R:=F) segreWeightA 3)
  fin_cases i
  · exact h0.mul h2
  · exact h0.mul h3
  · exact h1.mul h2
  · exact h1.mul h3

theorem segreParam_weightB (i:Fin 4):
    (segreParam (F:=F) i).IsWeightedHomogeneous segreWeightB 1 := by
  have h0:(X (0:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightB 0:=by simpa [segreWeightB] using (isWeightedHomogeneous_X (R:=F) segreWeightB 0)
  have h1:(X (1:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightB 0:=by simpa [segreWeightB] using (isWeightedHomogeneous_X (R:=F) segreWeightB 1)
  have h2:(X (2:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightB 1:=by simpa [segreWeightB] using (isWeightedHomogeneous_X (R:=F) segreWeightB 2)
  have h3:(X (3:Fin 4):MvPolynomial (Fin 4) F).IsWeightedHomogeneous segreWeightB 1:=by simpa [segreWeightB] using (isWeightedHomogeneous_X (R:=F) segreWeightB 3)
  fin_cases i
  · exact h0.mul h2
  · exact h0.mul h3
  · exact h1.mul h2
  · exact h1.mul h3

def segreMatrixFamily (M:(Fin 4→F)→ₗ[F]MatThree F):MatThree (MvPolynomial (Fin 4) F):=
  (linearMatrixPolynomial M).map (aeval (segreParam (F:=F)))

theorem segreMatrix_eval (M:(Fin 4→F)→ₗ[F]MatThree F) (a b:Fin 2→F):
    (segreMatrixFamily M).map (eval (segreJoin a b))=M (segreCoords a b) := by
  rw [←linearMatrixPolynomial_eval M (segreCoords a b)]
  ext i j
  rw [show (segreMatrixFamily M).map (eval (segreJoin a b)) i j=
    eval (segreJoin a b) (aeval segreParam (linearMatrixPolynomial M i j)) by rfl,eval_comp_substitution]
  have he:(fun k=>eval (segreJoin a b) (segreParam k))=segreCoords a b:=by
    funext k
    fin_cases k <;> simp [segreParam,segreJoin,segreCoords]
  rw [he]
  rfl

theorem segreMatrix_weighted (M:(Fin 4→F)→ₗ[F]MatThree F)
    (w:Fin 4→Nat) (hw:∀i,(segreParam (F:=F) i).IsWeightedHomogeneous w 1) (i j:Fin 3):
    (segreMatrixFamily M i j).IsWeightedHomogeneous w 1 := by
  simp only [segreMatrixFamily,Matrix.map_apply,linearMatrixPolynomial,map_sum,map_mul,aeval_C,aeval_X,MvPolynomial.algebraMap_eq]
  exact IsWeightedHomogeneous.sum Finset.univ _ _ (fun p _=>(hw p).C_mul _)

theorem hinv_smooth_constant_rank_impossible
    (M:(Fin 4→F)→ₗ[F]MatThree F) (k:Fin 4→MvPolynomial (Fin 2) F)
    (hk:∀i,(k i).IsHomogeneous 6) (hbase:BinaryBasepointFree k)
    (hK:SexticKernelData M k) (hUnique:SexticUniqueKernelData M k)
    (hQ:k 0*k 3=k 1*k 2)
    (hD:(segreMatrixFamily M).det=0)
    (hA:∀y:Fin 4→F,y≠0→y 0*y 3=y 1*y 2→(M y).adjugate≠0):False := by
  obtain ⟨a,b,m,n,hmn,hBa,hBb,hAa,hBb',hEq⟩:=segre_factor_binary k hk hbase hQ
  let P:=segreMatrixFamily M
  have hP(p q:Fin 2→F)(hp:p≠0)(hq:q≠0):(P.map (eval (segreJoin p q))).adjugate≠0:=by
    rw [segreMatrix_eval]
    exact hA _ (segreCoords_nonzero p q hp hq) (by simp [segreCoords];ring)
  have hAdj:P.adjugate≠0:=by
    intro hz
    have hh:=congrArg (fun A:MatThree (MvPolynomial (Fin 4) F)=>A.map (eval (segreJoin ![1,0] ![1,0]))) hz
    rw [matrixPolynomial_eval_adjugate] at hh
    exact hP ![1,0] ![1,0] (by intro h0;have h1:=congrFun h0 0;simp at h1)
      (by intro h0;have h1:=congrFun h0 0;simp at h1) (by simpa using hh)
  obtain ⟨u,v,c,e,hu,hv,hprim,hce,hU,hV,hUV⟩:=polynomial_primitive_kernel_family P segreWeightA 1
    (segreMatrix_weighted M segreWeightA segreParam_weightA) hD hAdj
  obtain ⟨d,f,hdf,hU',hV'⟩:=weighted_rankOne_factor_uniform segreWeightB u v hu hv 2 (fun i j=>by
    rw [←hUV]
    exact weighted_adjugate_homogeneous P segreWeightB 1 (segreMatrix_weighted M segreWeightB segreParam_weightB) i j)
  have hUeval(p q:Fin 2→F)(hp:p≠0)(hq:q≠0):
      let U:Fin 3→F:=fun j=>eval (segreJoin p q) (u j)
      U≠0∧(M (segreCoords p q)).mulVec U=0 := by
    have hh:=evaluated_kernel_vector P hD u v hUV (segreJoin p q) (hP p q hp hq)
    rwa [segreMatrix_eval] at hh
  have hUbase(p q:Fin 2→F)(hp:p≠0)(hq:q≠0):∃i,eval (segreJoin p q) (u i)≠0:=
    M3Pointcap.exists_nonzero_coord (hUeval p q hp hq).1
  obtain ⟨hvarA,hvarB⟩:=segre_kernel_variation M k hK hUnique a b hBa hBb hEq u hUeval
  have hCross(x:Fin 2→F)(hx:x≠0):∀i j,
      eval (segreJoin (fun q=>eval x (a q)) (fun q=>eval x (b q))) (u i)*eval x (binaryVeronese j)=
      eval (segreJoin (fun q=>eval x (a q)) (fun q=>eval x (b q))) (u j)*eval x (binaryVeronese i):=by
    let p:=fun j=>eval x (a j)
    let q:=fun j=>eval x (b j)
    let w:Fin 3→F:=fun j=>eval x (binaryVeronese j)
    have hw:w≠0:=by obtain ⟨i,hi⟩:=binaryVeronese_basepointFree x hx;intro hz;exact hi (congrFun hz i)
    have he:segreCoords p q=(fun j=>eval x (k j)):=by
      rw [hEq]
      funext j
      fin_cases j <;> simp [segreCoords,p,q,map_mul]
    have hAdj':(P.map (eval (segreJoin p q))).adjugate≠0:=by
      rw [segreMatrix_eval,he];exact (hK x hx).1
    have hKer:(P.map (eval (segreJoin p q))).mulVec w=0:=by
      rw [segreMatrix_eval,he];exact (hK x hx).2.2
    exact evaluated_kernel_cross P hD u v hUV (segreJoin p q) hAdj' w hw hKer
  exact smooth_kernel_degree_impossible u c d hU hU' hUbase hvarA hvarB a b m n hmn hAa hBb' hBa hBb hCross

set_option pp.fullNames true
#print axioms segreMatrix_eval
#print axioms segreMatrix_weighted
#print axioms hinv_smooth_constant_rank_impossible
end M3Integration
