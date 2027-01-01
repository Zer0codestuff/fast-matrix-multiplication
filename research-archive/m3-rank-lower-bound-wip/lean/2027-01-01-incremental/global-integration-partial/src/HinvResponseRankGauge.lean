import HinvResponseGaugeTerminal

/-! Exact ambient gauges for full two-by-two response image and
for the trace-zero rank-three image. The latter requires only
one coordinate on its one-dimensional kernel. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

def matrixTwoVecLin : Matrix (Fin 2) (Fin 2) F→ₗ[F](Fin 4→F) where
  toFun M:=![M 0 0,M 0 1,M 1 0,M 1 1]
  map_add' X Y:=by funext i;fin_cases i <;>rfl
  map_smul' c X:=by funext i;fin_cases i <;>rfl

theorem matrixTwoVecLin_bijective : Function.Bijective (matrixTwoVecLin (F:=F)) := by
  constructor
  · intro X Y h
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
    · exact congrFun h 3
  · intro y
    refine ⟨!![y 0,y 1;y 2,y 3],?_⟩
    funext j
    fin_cases j <;>rfl

theorem full_response_segre_gauge (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hRank:Module.finrank F R.range=4):
    ∃A:(Fin 4→F)≃ₗ[F](Fin 4→F),∀y,(R (A.symm y)).det=0↔y 0*y 3=y 1*y 2 := by
  have hK:R.ker=⊥:=by
    have hh:=R.finrank_range_add_finrank_ker
    rw [hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hR:Function.Bijective R:=by
    refine ⟨LinearMap.ker_eq_bot.mp hK,?_⟩
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [hRank]
    simp [Module.finrank_matrix]
  let A:=LinearEquiv.ofBijective ((matrixTwoVecLin (F:=F)).comp R) (matrixTwoVecLin_bijective.comp hR)
  refine ⟨A,?_⟩
  intro y
  have he:matrixTwoVecLin (R (A.symm y))=y:=A.apply_symm_apply y
  have hh(i:Fin 4):matrixTwoVecLin (R (A.symm y)) i=y i:=congrFun he i
  rw [Matrix.det_fin_two,show R (A.symm y) 0 0=y 0 from hh 0,
    show R (A.symm y) 0 1=y 1 from hh 1,
    show R (A.symm y) 1 0=y 2 from hh 2,
    show R (A.symm y) 1 1=y 3 from hh 3,sub_eq_zero]

def traceZeroCoords (N:Matrix (Fin 2) (Fin 2) F)
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (ell:(Fin 4→F)→ₗ[F]F):
    (Fin 4→F)→ₗ[F](Fin 4→F) where
  toFun x:=![(R x*N) 0 1,(R x*N) 0 0,-(R x*N) 1 0,ell x]
  map_add' x y:=by funext i;fin_cases i <;> simp [Matrix.add_mul,Matrix.add_apply] <;> ring
  map_smul' c x:=by funext i;fin_cases i <;>simp [Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] <;>ring

theorem trace_zero_response_cone_gauge
    (R:(Fin 4→F)→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hRank:Module.finrank F R.range=3)
    (N:Matrix (Fin 2) (Fin 2) F) (hN:N.det≠0)
    (hTrace:∀x,(R x*N) 0 0+(R x*N) 1 1=0):
    ∃A:(Fin 4→F)≃ₗ[F](Fin 4→F),∀y,(R (A.symm y)).det=0↔y 0*y 2=(y 1)^2 := by
  have hKd:Module.finrank F R.ker=1:=by
    have hh:=R.finrank_range_add_finrank_ker
    rw [hRank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  have hK:R.ker≠⊥:=by intro hz;rw [hz,finrank_bot] at hKd;omega
  obtain ⟨x0,hx0,hx0'⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hK
  obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord hx0'
  let ell:(Fin 4→F)→ₗ[F]F:=LinearMap.proj i
  let G:=traceZeroCoords N R ell
  have hG:Function.Injective G:=by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have he:=LinearMap.mem_ker.mp hx
    have hz:R x*N=0:=by
      have h00:(R x*N) 0 0=0:=congrFun he 1
      have h01:(R x*N) 0 1=0:=congrFun he 0
      have h10:(R x*N) 1 0=0:=neg_eq_zero.mp (congrFun he 2)
      have h11:(R x*N) 1 1=0:=by
        have hh:=hTrace x
        rw [h00,zero_add] at hh
        exact hh
      ext p q
      fin_cases p <;> fin_cases q <;> first | exact h00 | exact h01 | exact h10 | exact h11
    have hRx:R x=0:=by
      have hh:=congrArg (fun M:Matrix (Fin 2) (Fin 2) F=>M*N⁻¹) hz
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN),Matrix.mul_one,Matrix.zero_mul] at hh
      exact hh
    have hline:F∙x0=R.ker:=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx0) (by rw [finrank_span_singleton hx0',hKd])
    have hmem:x∈F∙x0:=hline.symm ▸ LinearMap.mem_ker.mpr hRx
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
    have hxi:x i=0:=congrFun he 3
    have hh:=congrFun hc i
    change c*x0 i=x i at hh
    rw [hxi] at hh
    rw [←hc,(mul_eq_zero.mp hh).resolve_right hi,zero_smul]
  have hBij:Function.Bijective G:=⟨hG,LinearMap.surjective_of_injective hG⟩
  let A:=LinearEquiv.ofBijective G hBij
  refine ⟨A,?_⟩
  intro y
  let x:=A.symm y
  have he:G x=y:=A.apply_symm_apply y
  have h01:(R x*N) 0 1=y 0:=congrFun he 0
  have h00:(R x*N) 0 0=y 1:=congrFun he 1
  have h10:-(R x*N) 1 0=y 2:=congrFun he 2
  have h11:(R x*N) 1 1= -y 1:=by
    have hh:=hTrace x
    rw [h00] at hh
    linear_combination hh
  have hdet:(R x*N).det=y 0*y 2-(y 1)^2:=by
    rw [Matrix.det_fin_two,h01,h00,h11,show (R x*N) 1 0= -y 2 by rw [←h10,neg_neg]]
    ring
  rw [Matrix.det_mul] at hdet
  constructor
  · intro hz
    change (R x).det=0 at hz
    rw [hz,zero_mul] at hdet
    exact sub_eq_zero.mp hdet.symm
  · intro hz
    rw [hz,sub_self] at hdet
    exact (mul_eq_zero.mp hdet).resolve_right hN

set_option pp.fullNames true
#print axioms matrixTwoVecLin_bijective
#print axioms full_response_segre_gauge
#print axioms trace_zero_response_cone_gauge
end M3Integration
