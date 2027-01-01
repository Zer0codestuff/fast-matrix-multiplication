import HinvResponseRankGauge
import MovingHankelPhysicalNormal

/-! A rank-three two-by-two matrix bank has a nonzero trace
normal. This proof uses only a three-element basis and
rank-nullity on the four-dimensional literal matrix space. -/
noncomputable section
namespace M3Integration
open Classical Module M3Native M3Foundation
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

theorem trace_normal_two_response
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hRank:Module.finrank F R.range=3):
    ∃N:Matrix (Fin 2) (Fin 2) F,N≠0∧∀x,(R x*N) 0 0+(R x*N) 1 1=0 := by
  let b:=Module.finBasisOfFinrankEq F R.range hRank
  let f:Matrix (Fin 2) (Fin 2) F→ₗ[F](Fin 3→F):=
    LinearMap.pi (fun j=>tracePairLin (b j).val)
  have hr:=Submodule.finrank_le f.range
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hr
  have hd:=f.finrank_range_add_finrank_ker
  simp [Module.finrank_matrix,Fintype.card_fin] at hd
  have hK:f.ker≠⊥:=by intro hz;rw [hz,finrank_bot] at hd;omega
  obtain ⟨N,hN,hN0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨N,hN0,?_⟩
  intro x
  let z:R.range:=R.rangeRestrict x
  have hh:∑j:Fin 3,b.repr z j • (b j).val=R x:=by
    have he:=congrArg (fun y:R.range=>y.val) (b.sum_repr z)
    simp only [Submodule.coe_sum,Submodule.coe_smul] at he
    change (∑j:Fin 3,b.repr z j • (b j).val)=R x at he
    exact he
  have hSym(C D:Matrix (Fin 2) (Fin 2) F):tracePairLin C D=tracePairLin D C:=by
    simp only [tracePairLin_trace]
    exact Matrix.trace_mul_comm _ _
  have he:tracePairLin (R x) N=0:=by
    rw [hSym,←hh,map_sum]
    simp only [map_smul,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hSym,show tracePairLin (b j).val N=0 from congrFun (LinearMap.mem_ker.mp hN) j,mul_zero]
  rw [tracePairLin_trace,Matrix.trace,Fin.sum_univ_two] at he
  exact he

theorem matrixTwo_singular_outer (N:Matrix (Fin 2) (Fin 2) F)
    (hN:N≠0) (hd:N.det=0):
    ∃u v:Fin 2→F,u≠0∧v≠0∧N=Matrix.vecMulVec u v := by
  obtain ⟨p,q,hpq⟩:∃p q:Fin 2,N p q≠0:=by
    by_contra hn
    push Not at hn
    exact hN (Matrix.ext hn)
  have hm:∀p q i j:Fin 2,N p i*N q j=N p j*N q i:=by
    rw [Matrix.det_fin_two,sub_eq_zero] at hd
    intro p q i j
    fin_cases p <;> fin_cases q <;> fin_cases i <;> fin_cases j <;> 
      first | rfl | exact hd | exact hd.symm | simpa [mul_comm] using hd | simpa [mul_comm] using hd.symm
  let u:=N.col q
  let v:Fin 2→F:=fun j=>N p j/N p q
  have hu:u≠0:=by intro hz;exact hpq (congrFun hz p)
  have hv:v≠0:=by
    intro hz
    have he:=congrFun hz q
    change N p q/N p q=0 at he
    rw [div_self hpq] at he
    exact one_ne_zero he
  refine ⟨u,v,hu,hv,?_⟩
  ext i j
  change N i j=N i q*(N p j/N p q)
  apply mul_right_cancel₀ hpq
  rw [mul_assoc,div_mul_cancel₀ _ hpq]
  exact hm i p j q

theorem matrixTwo_det_rows_ne (u v:Fin 2→F) (hu:u≠0) (hv:v∉F∙u):
    (Matrix.of ![u,v]:Matrix (Fin 2) (Fin 2) F).det≠0 := by
  intro hz
  have he:u 0*v 1-u 1*v 0=0:=by simpa [Matrix.det_fin_two] using hz
  apply hv
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hu
  refine Submodule.mem_span_singleton.mpr ⟨v i/u i,?_⟩
  funext j
  change v i/u i*u j=v j
  apply mul_right_cancel₀ hi
  rw [mul_comm (v i/u i) (u j),mul_assoc,div_mul_cancel₀ _ hi]
  fin_cases i <;> fin_cases j
  · change u 0*v 0=v 0*u 0;ring
  · change u 1*v 0=v 1*u 0;linear_combination -he
  · change u 0*v 1=v 0*u 1;linear_combination he
  · change u 1*v 1=v 1*u 1;ring

theorem rank_one_trace_normal_split
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (N:Matrix (Fin 2) (Fin 2) F) (hN:N≠0) (hDet:N.det=0)
    (hTrace:∀x,(R x*N) 0 0+(R x*N) 1 1=0):
    ∃L L':(Fin 4→F)→ₗ[F]F,∀x,(R x).det=L x*L' x := by
  obtain ⟨u,v,hu,hv,hUV⟩:=matrixTwo_singular_outer N hN hDet
  obtain ⟨u',hu'⟩:=binary_outside_line u hu
  obtain ⟨v',hv'⟩:=binary_outside_line v hv
  let A:Matrix (Fin 2) (Fin 2) F:=Matrix.of ![v,v']
  let B:Matrix (Fin 2) (Fin 2) F:= (Matrix.of ![u,u']).transpose
  have hA:A.det≠0:=matrixTwo_det_rows_ne v v' hv hv'
  have hB:B.det≠0:=by
    rw [Matrix.det_transpose]
    exact matrixTwo_det_rows_ne u u' hu hu'
  let S:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F := {
    toFun x:=A*R x*B
    map_add' x y:=by rw [map_add,Matrix.mul_add,Matrix.add_mul]
    map_smul' c x:=by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul];rfl }
  have h00(x:Fin 4→F):S x 0 0=0:=by
    have hh:=hTrace x
    rw [hUV,Matrix.mul_vecMulVec] at hh
    simp only [Matrix.vecMulVec_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hh
    change ((A*R x)*B) 0 0=0
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    change (v 0*R x 0 0+v 1*R x 1 0)*u 0+(v 0*R x 0 1+v 1*R x 1 1)*u 1=0
    linear_combination hh
  let l:(Fin 4→F)→ₗ[F]F:=(LinearMap.proj 1).comp ((LinearMap.proj 0).comp S)
  let m:(Fin 4→F)→ₗ[F]F:=(LinearMap.proj 0).comp ((LinearMap.proj 1).comp S)
  refine ⟨(-((A.det*B.det)⁻¹)) • l,m,?_⟩
  intro x
  have hdet:(S x).det= A.det*(R x).det*B.det:=by
    change (A*R x*B).det=_
    rw [Matrix.det_mul,Matrix.det_mul]
  rw [Matrix.det_fin_two,h00,zero_mul,zero_sub] at hdet
  change (R x).det=(-((A.det*B.det)⁻¹))*(S x 0 1)*(S x 1 0)
  field_simp [hA,hB]
  linear_combination -hdet

set_option pp.fullNames true
#print axioms trace_normal_two_response
#print axioms matrixTwo_singular_outer
#print axioms rank_one_trace_normal_split
end M3Integration
