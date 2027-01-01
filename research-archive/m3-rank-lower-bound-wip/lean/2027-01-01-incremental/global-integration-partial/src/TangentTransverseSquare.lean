import TangentWeightedDyads
import QuadraticAlternating

/-! Recover the exact quadratic kernel on the active second-word
support from one transverse derivative. The inactive b and s are
zero. A quadratic with zero polarization and vanishing on a
spanning family is zero in every characteristic. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {K I:Type*} [Field K] [Fintype I]

theorem weightedDyad_rightzero_congr
    (g:I→K) (a a' b:I→Fin 3→K)
    (h:∀ i,b i≠0→a i=a' i) :
    weightedDyad g 1 a b=weightedDyad g 1 a' b := by
  rw [weightedDyad,weightedDyad]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hb:b i=0
  · rw [hb,Matrix.vecMulVec_zero,Matrix.vecMulVec_zero]
  · rw [h i hb]

theorem transverse_weighted_square
    (gamma:MatThree K→I→K) (lambda delta:I→K)
    (b s r:I→Fin 3→K) (Kmat:MatThree K) (k:K)
    (hr:∀ i,b i≠0→ r i=delta i • b i+lambda i • s i+Kmat.mulVec (lambda i • b i))
    (hbb:∀ C,weightedDyad (gamma C) lambda b b=0)
    (hbs:∀ C,weightedDyad (gamma C) lambda b s=(-k) • C)
    (hrb:∀ C,weightedDyad (gamma C) 1 r b=k • C) :
    ∀ C,weightedDyad (gamma C) delta b b=k • (C+C.transpose) := by
  intro C
  let r':I→Fin 3→K:=fun i=>delta i • b i+lambda i • s i+Kmat.mulVec (lambda i • b i)
  have he:weightedDyad (gamma C) 1 r b=weightedDyad (gamma C) 1 r' b:=
    weightedDyad_rightzero_congr _ _ _ _ hr
  have hh:=weightedDyad_expand_tangent (gamma C) lambda delta b b s r' Kmat (fun _=>rfl)
  have hs:weightedDyad (gamma C) lambda s b=(-k) • C.transpose:=by
    rw [←weightedDyad_transpose,hbs,Matrix.transpose_smul]
  rw [←he,hrb,hs,hbb,Matrix.mul_zero,add_zero] at hh
  have he:weightedDyad (gamma C) delta b b=k • C-(-k) • C.transpose:=
    eq_sub_of_add_eq hh.symm
  rw [he,neg_smul,sub_neg_eq_add,smul_add]

theorem zero_polar_quad_add (N:MatThree K)
    (hp:∀ i j,N i j+N j i=0) (x y:Fin 3→K) :
    frobToDual N (Matrix.vecMulVec (x+y) (x+y))=
      frobToDual N (Matrix.vecMulVec x x)+frobToDual N (Matrix.vecMulVec y y) := by
  rw [frobToDual_apply_all,frobToDual_apply_all,frobToDual_apply_all]
  simp only [Matrix.vecMulVec_apply,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]
  have hcross:(∑ i:Fin 3,∑ j:Fin 3,N i j*(x i*y j))+
      ∑ i:Fin 3,∑ j:Fin 3,N i j*(y i*x j)=0:=by
    rw [Finset.sum_comm (f:=fun i j=>N i j*(y i*x j)),←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _=(N i j+N j i)*(x i*y j):=by ring
      _=0:=by rw [hp,zero_mul]
  calc
    _= (∑ i:Fin 3,∑ j:Fin 3,N i j*(x i*x j))+
      (∑ i:Fin 3,∑ j:Fin 3,N i j*(y i*y j))+
      ((∑ i:Fin 3,∑ j:Fin 3,N i j*(x i*y j))+
      (∑ i:Fin 3,∑ j:Fin 3,N i j*(y i*x j))):=by abel
    _=_:=by rw [hcross,add_zero]

theorem transverse_quadric_kernel
    (gamma:MatThree K→I→K) (delta:I→K) (b:I→Fin 3→K)
    (hb:Submodule.span K (Set.range b)=⊤) (k:K) (hk:k≠0)
    (hMoment:∀ C,weightedDyad (gamma C) delta b b=k • (C+C.transpose)) :
    ∀ N:MatThree K,
      (∀ i,frobToDual N (Matrix.vecMulVec (b i) (b i))=0)→N∈alternatingThreeBank := by
  intro N hN
  have hsym(C:MatThree K):frobToDual N (C+C.transpose)=0:=by
    have hh:=congrArg (frobToDual N) (hMoment C)
    rw [weightedDyad_frob,map_smul] at hh
    simp only [hN,mul_zero,Finset.sum_const_zero] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left hk
  have hp:∀ i j,N i j+N j i=0 := by
    intro i j
    have hh:=hsym (Matrix.vecMulVec (Pi.single i (1:K)) (Pi.single j 1))
    rw [map_add,frobToDual_apply_all,frobToDual_apply_all] at hh
    simpa [Matrix.vecMulVec_apply,Matrix.transpose_apply,Pi.single_apply,ite_mul,mul_ite] using hh
  let S:Submodule K (Fin 3→K):={
    carrier:={x|frobToDual N (Matrix.vecMulVec x x)=0}
    zero_mem':=by simp
    add_mem':=by
      intro x y hx hy
      change frobToDual N (Matrix.vecMulVec x x)=0 at hx
      change frobToDual N (Matrix.vecMulVec y y)=0 at hy
      change frobToDual N (Matrix.vecMulVec (x+y) (x+y))=0
      rw [zero_polar_quad_add N hp,hx,hy,add_zero]
    smul_mem':=by
      intro a x hx
      change frobToDual N (Matrix.vecMulVec x x)=0 at hx
      change frobToDual N (Matrix.vecMulVec (a • x) (a • x))=0
      rw [Matrix.smul_vecMulVec,Matrix.vecMulVec_smul,map_smul,map_smul,hx,smul_zero,smul_zero] }
  have hle:Submodule.span K (Set.range b)≤S:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hN i)
  apply all_squares_zero_implies_alternating
  intro x
  exact hle (by rw [hb];exact Submodule.mem_top)

set_option pp.fullNames true
#print axioms weightedDyad_rightzero_congr
#print axioms transverse_weighted_square
#print axioms zero_polar_quad_add
#print axioms transverse_quadric_kernel
end M3Integration
