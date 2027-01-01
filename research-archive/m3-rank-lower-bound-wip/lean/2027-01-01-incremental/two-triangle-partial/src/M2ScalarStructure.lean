import M2SixTerminal

/-! Native M2⊕nonzero scalar: exact six mixed-coordinate
vanishing identities, scalar weight nonzero. No direct-sum
additivity theorem is assumed. The only base rank bound is the
independently proved M2≥7. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M2Tape" => MatrixTape K (Fin 2) (Fin 2) (Fin 2) I

structure M2ScalarDecomposition (K I:Type*) [Field K] [Fintype I] where
  T:MatrixTape K (Fin 2) (Fin 2) (Fin 2) I
  exact:T.BrentExact
  a:I→K
  b:I→K
  c:I→K
  u₀:∀q s s' p':Fin 2, (∑i:I,a i*T.V i q s*T.W i s' p')=0
  v₀:∀p q s' p':Fin 2, (∑i:I,T.U i p q*b i*T.W i s' p')=0
  w₀:∀p q q' s:Fin 2, (∑i:I,T.U i p q*T.V i q' s*c i)=0
  uv₀:∀s' p':Fin 2, (∑i:I,a i*b i*T.W i s' p')=0
  vw₀:∀p q:Fin 2, (∑i:I,T.U i p q*b i*c i)=0
  wu₀:∀q s:Fin 2, (∑i:I,a i*T.V i q s*c i)=0
  scalar:(∑i:I,a i*b i*c i)≠0

namespace M2ScalarDecomposition
variable (D:M2ScalarDecomposition (K:=K) (I:=I))

def rotate:M2ScalarDecomposition (K:=K) (I:=I) where
  T:=D.T.rotate
  exact:=D.exact.rotate
  a:=D.b
  b:=D.c
  c:=D.a
  u₀:=by intro s p p' q';simpa only [MatrixTape.rotate,mul_comm,mul_left_comm,mul_assoc] using D.v₀ p' q' s p
  v₀:=by intro q s p' q';simpa only [MatrixTape.rotate,mul_comm,mul_left_comm,mul_assoc] using D.w₀ p' q' q s
  w₀:=by intro q s s' p;simpa only [MatrixTape.rotate,mul_comm,mul_left_comm,mul_assoc] using D.u₀ q s s' p
  uv₀:=by intro p q;simpa only [MatrixTape.rotate,mul_comm,mul_left_comm,mul_assoc] using D.vw₀ p q
  vw₀:=by intro q s;simpa only [MatrixTape.rotate,mul_comm,mul_left_comm,mul_assoc] using D.wu₀ q s
  wu₀:=by intro s p;simpa only [MatrixTape.rotate,mul_comm,mul_left_comm,mul_assoc] using D.uv₀ s p
  scalar:=by simpa only [mul_comm,mul_left_comm,mul_assoc] using D.scalar

def firstShift (p:I):M2Tape:=⟨fun i=>D.T.U i-D.a i • ((D.a p)⁻¹ • D.T.U p),D.T.V,D.T.W⟩

theorem firstShift_kills (p:I) (hp:D.a p≠0):(D.firstShift p).U p=0:=by
  change D.T.U p-D.a p • ((D.a p)⁻¹ • D.T.U p)=0
  rw [smul_smul,mul_inv_cancel₀ hp,one_smul,sub_self]

theorem firstShift_exact (p:I):(D.firstShift p).BrentExact:=by
  classical
  intro x y y' z z' x'
  have he (i:I):(D.firstShift p).U i x y*(D.firstShift p).V i y' z*(D.firstShift p).W i z' x'=
      D.T.U i x y*D.T.V i y' z*D.T.W i z' x' -
      ((D.a p)⁻¹*D.T.U p x y)*(D.a i*D.T.V i y' z*D.T.W i z' x'):=by
    simp [firstShift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.u₀,mul_zero,sub_zero]
  exact D.exact x y y' z z' x'

theorem firstShift_mixed (p:I) (x y z' x':Fin 2):
    ∑i,(D.firstShift p).U i x y*D.b i*D.T.W i z' x'=0:=by
  have he (i:I):(D.firstShift p).U i x y*D.b i*D.T.W i z' x'=
      D.T.U i x y*D.b i*D.T.W i z' x' - ((D.a p)⁻¹*D.T.U p x y)*(D.a i*D.b i*D.T.W i z' x'):=by
    simp [firstShift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.v₀,D.uv₀,mul_zero,sub_zero]

theorem firstShift_scalar (p:I) (x y:Fin 2):
    (∑i,(D.firstShift p).U i x y*D.b i*D.c i)=
      -(((D.a p)⁻¹*D.T.U p x y)*(∑i,D.a i*D.b i*D.c i)):=by
  have he (i:I):(D.firstShift p).U i x y*D.b i*D.c i=
      D.T.U i x y*D.b i*D.c i-((D.a p)⁻¹*D.T.U p x y)*(D.a i*D.b i*D.c i):=by
    simp [firstShift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.vw₀,zero_sub]

include D in
theorem m2Scalar_rank_ge_eight:8≤Fintype.card I:=by
  classical
  have hn:∃p:I,D.a p≠0:=by
    by_contra! hz
    exact D.scalar (by simp [hz])
  obtain ⟨p,hp⟩:=hn
  have hm:=m2_nonzero_terms_card (D.firstShift p) (D.firstShift_exact p) (Finset.univ.erase p) (by
    intro j hj
    have he:j=p:=by by_contra hn;exact hj (Finset.mem_erase.mpr ⟨hn,Finset.mem_univ _⟩)
    subst j
    exact Or.inl (D.firstShift_kills p hp))
  rw [Finset.card_erase_of_mem (Finset.mem_univ p),Finset.card_univ] at hm
  omega

end M2ScalarDecomposition
#print axioms M2ScalarDecomposition.rotate
#print axioms M2ScalarDecomposition.firstShift_exact
#print axioms M2ScalarDecomposition.firstShift_mixed
#print axioms M2ScalarDecomposition.firstShift_scalar
#print axioms M2ScalarDecomposition.m2Scalar_rank_ge_eight
end M3TwoTriangle
