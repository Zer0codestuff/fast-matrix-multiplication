import QuadraticCompletionGauge
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Elementary full Hankel bank on 3×3 matrices. Its projective rank-one
locus is exactly the quadratic Veronese, including characteristic two. -/
open scoped Matrix BigOperators
namespace M3Integration
open Module
variable {K:Type*} [Field K]

def hankelBank (K:Type*) [Field K] : Submodule K (MatThree K) where
  carrier := {M | ∀ i j p q:Fin 3, i.val+j.val=p.val+q.val→M i j=M p q}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN i j p q he
    change M i j+N i j=M p q+N p q
    rw [hM i j p q he,hN i j p q he]
  smul_mem' := by
    intro c M hM i j p q he
    change c*M i j=c*M p q
    rw [hM i j p q he]

def hankelMap (K:Type*) [Field K] : (Fin 5→K)→ₗ[K] MatThree K where
  toFun z i j:=z ⟨i.val+j.val,by have hi:=i.isLt;have hj:=j.isLt;omega⟩
  map_add' z w := by ext i j;rfl
  map_smul' c z := by ext i j;rfl

theorem hankelMap_range : (hankelMap K).range=hankelBank K := by
  classical
  apply le_antisymm
  · rintro M ⟨z,rfl⟩
    intro i j p q h
    change z _=z _
    congr 1
    exact Fin.ext h
  · intro M hm
    let z:Fin 5→K:=![M 0 0,M 0 1,M 0 2,M 1 2,M 2 2]
    refine ⟨z,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hankelMap,z] <;> first | exact hm _ _ _ _ rfl | exact (hm _ _ _ _ rfl).symm

theorem hankelMap_injective : Function.Injective (hankelMap K) := by
  intro z w h
  funext i
  fin_cases i
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 0) 1
  · exact congrFun (congrFun h 0) 2
  · exact congrFun (congrFun h 1) 2
  · exact congrFun (congrFun h 2) 2

theorem hankelBank_finrank : Module.finrank K (hankelBank K)=5 := by
  rw [←hankelMap_range]
  have h := (LinearEquiv.ofInjective (hankelMap K) hankelMap_injective).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact h.symm

theorem symmetric_rankone_proportional (a b:Fin 3→K)
    (ha:a≠0) (hb:b≠0)
    (hs:∀ i j,a i*b j=a j*b i) :
    ∃ c:K,c≠0 ∧ b=c • a := by
  classical
  have hSome:∃ i,a i≠0:=by
    by_contra! H
    apply ha
    funext i
    exact H i
  obtain ⟨i,hai⟩:=hSome
  have hbi:b i≠0:=by
    intro H
    apply hb
    funext j
    have hj:=hs i j
    rw [H,mul_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_left hai
  refine ⟨b i/a i,div_ne_zero hbi hai,?_⟩
  funext j
  have hj:=hs i j
  change b j=(b i/a i)*a j
  field_simp
  simpa [mul_comm] using hj

theorem hankel_rankone_quadratic (a b:Fin 3→K)
    (ha:a≠0) (hb:b≠0)
    (h:Matrix.vecMulVec a b∈hankelBank K) :
    ∃ l m c d:K,(l≠0 ∨ m≠0) ∧ c≠0 ∧ d≠0 ∧
      a=c • binaryQuadratic l m ∧ b=d • binaryQuadratic l m := by
  have hsym (i j:Fin 3):a i*b j=a j*b i := by
    exact h i j j i (Nat.add_comm _ _)
  obtain ⟨k,hk,hbk⟩:=symmetric_rankone_proportional a b ha hb hsym
  have heq : a 0*a 2=a 1*a 1 := by
    have hh:=h 0 2 1 1 (by decide)
    change a 0*b 2=a 1*b 1 at hh
    rw [hbk] at hh
    simp only [Pi.smul_apply,smul_eq_mul] at hh
    apply mul_left_cancel₀ hk
    calc
      _=a 0*(k*a 2) := by ring
      _=a 1*(k*a 1) := hh
      _=_ := by ring
  by_cases h0:a 0=0
  · have h1:a 1=0 := by
      rw [h0,zero_mul] at heq
      exact (mul_eq_zero.mp heq.symm).elim id id
    have h2:a 2≠0 := by
      intro H
      apply ha
      funext i
      fin_cases i <;> simp [h0,h1,H]
    have hqa:a=a 2 • binaryQuadratic 0 1 := by
      funext i
      fin_cases i <;> simp [binaryQuadratic,h0,h1]
    exact ⟨0,1,a 2,k*a 2,Or.inr one_ne_zero,h2,mul_ne_zero hk h2,hqa,
      by calc
        b=k • a := hbk
        _=k • (_ • _) := congrArg (fun z=>k • z) hqa
        _=_ := smul_smul _ _ _⟩
  · let t:=a 1/a 0
    have hqa:a=a 0 • binaryQuadratic 1 t := by
      funext i
      fin_cases i
      · simp [binaryQuadratic]
      · simp [binaryQuadratic,t]
        field_simp
      · change a 2=a 0*(a 1/a 0)^2
        field_simp
        simpa [mul_comm,pow_two] using heq
    exact ⟨1,t,a 0,k*a 0,Or.inl one_ne_zero,h0,mul_ne_zero hk h0,hqa,
      by calc
        b=k • a := hbk
        _=k • (_ • _) := congrArg (fun z=>k • z) hqa
        _=_ := smul_smul _ _ _⟩

theorem quadratic_dyad_hankel (l m:K) :
    Matrix.vecMulVec (binaryQuadratic l m) (binaryQuadratic l m)∈hankelBank K := by
  intro i j p q he
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [binaryQuadratic,Matrix.vecMulVec_apply] at he ⊢ <;> ring

#print axioms hankelMap_range
#print axioms hankelMap_injective
#print axioms hankelBank_finrank
#print axioms symmetric_rankone_proportional
#print axioms hankel_rankone_quadratic
#print axioms quadratic_dyad_hankel
end M3Integration
