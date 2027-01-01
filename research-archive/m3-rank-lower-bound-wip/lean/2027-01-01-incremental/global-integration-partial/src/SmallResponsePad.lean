import NativeInactiveBasisResponse

/-! Zero-padding a response space of dimension ≤2 preserves the
exact physical three-by-three response. -/
open scoped Matrix BigOperators
namespace M3Integration
variable {K:Type*} [Field K]
variable {d:Nat}

def responsePadMatrix (hd:d≤2) : Matrix (Fin 2) (Fin d) K:=
  fun p q=>if p=Fin.castLE hd q then 1 else 0

theorem responsePadMatrix_left (hd:d≤2) :
    (responsePadMatrix (K:=K) hd).transpose*responsePadMatrix (K:=K) hd=1 := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,responsePadMatrix,Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castLE hd i)]
  · by_cases h:i=j
    · subst j;simp
    · have he:Fin.castLE hd i≠Fin.castLE hd j:=fun h'=>h (Fin.ext (congrArg (fun x:Fin 2=>x.val) h'))
      simp [h,he]
  · intro p _ hp
    simp [hp]
  · simp

def padResponseLin {L:Type*} [AddCommGroup L] [Module K L]
    (hd:d≤2) (P:L→ₗ[K]Matrix (Fin 3) (Fin d) K) : L→ₗ[K]Matrix (Fin 3) (Fin 2) K where
  toFun X:=P X*(responsePadMatrix hd).transpose
  map_add' X Y:=by rw [map_add,Matrix.add_mul]
  map_smul' c X:=by simp [Matrix.smul_mul]

theorem paddedResponse_product {L:Type*} [AddCommGroup L] [Module K L]
    (hd:d≤2) (P:L→ₗ[K]Matrix (Fin 3) (Fin d) K) (ell:Matrix (Fin d) (Fin 3) K) (X:L) :
    padResponseLin hd P X*(responsePadMatrix hd*ell)=P X*ell := by
  change (P X*(responsePadMatrix hd).transpose)*(responsePadMatrix hd*ell)=_
  rw [Matrix.mul_assoc,←Matrix.mul_assoc _ (responsePadMatrix hd) ell,responsePadMatrix_left,Matrix.one_mul]

set_option pp.fullNames true
#print axioms responsePadMatrix_left
#print axioms paddedResponse_product
end M3Integration
