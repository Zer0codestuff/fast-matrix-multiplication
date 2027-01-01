import PartialPairGenericConic
/-! Projectively parametrizing a bank by the cross products of two
linear vector pencils gives a nonzero homogeneous quadratic relation.
Uses only the six-to-five rank cut on binary quartics in any field. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module
variable {K : Type*} [Field K]

def quadraticMonomials {R:Type*} [CommRing R] (a:Fin 3→R) : Fin 6→R :=
  ![a 0^2,a 1^2,a 2^2,a 0*a 1,a 0*a 2,a 1*a 2]

theorem quadraticMonomials_smul (c:K) (a:Fin 3→K) (j:Fin 6) :
    quadraticMonomials (c•a) j=c^2*quadraticMonomials a j := by
  fin_cases j <;> simp [quadraticMonomials,Pi.smul_apply,smul_eq_mul] <;> ring

def rowCross3 {R:Type*} [CommRing R] (a b:Fin 3→R) : Fin 3→R :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]

def crossPencil0 (x y:RowVector K×RowVector K):RowVector K:=rowCross3 x.2 y.2

def crossPencil1 (x y:RowVector K×RowVector K):RowVector K:=-(rowCross3 x.1 y.2+rowCross3 x.2 y.1)

def crossPencil2 (x y:RowVector K×RowVector K):RowVector K:=rowCross3 x.1 y.1

theorem crossPencil_eval (x y:RowVector K×RowVector K) (t:K) (p:Fin 3):
    rowCross3 (x.2-t•x.1) (y.2-t•y.1) p = crossPencil0 x y p+t*crossPencil1 x y p+t^2*crossPencil2 x y p := by
  fin_cases p <;> simp [crossPencil0,crossPencil1,crossPencil2,rowCross3,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul] <;> ring

def quarticProductCoeff (a b c:RowVector K) (p q:Fin 3):Fin 5→K:=
  ![a p*a q,a p*b q+b p*a q,a p*c q+b p*b q+c p*a q,b p*c q+c p*b q,c p*c q]

def quadMonomialPair : Fin 6→Fin 3×Fin 3 := ![(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]

theorem quarticProduct_eval (a b c:RowVector K) (p q:Fin 3) (t:K) :
    (a p+t*b p+t^2*c p)*(a q+t*b q+t^2*c q)=∑ j:Fin 5,quarticProductCoeff a b c p q j*t^(j.val) := by
  simp [quarticProductCoeff,Fin.sum_univ_succ]
  ring

theorem quadMonomialPair_eval (v:RowVector K) (j:Fin 6) :
    quadraticMonomials v j=v (quadMonomialPair j).1*v (quadMonomialPair j).2 := by
  fin_cases j <;> simp [quadraticMonomials,quadMonomialPair,pow_two]

def crossPencilQuadCoeffs (x y:RowVector K×RowVector K) (j:Fin 6):Fin 5→K :=
  quarticProductCoeff (crossPencil0 x y) (crossPencil1 x y) (crossPencil2 x y) (quadMonomialPair j).1 (quadMonomialPair j).2

theorem crossPencilQuadCoeffs_eval (x y:RowVector K×RowVector K) (j:Fin 6) (t:K) :
    quadraticMonomials (rowCross3 (x.2-t•x.1) (y.2-t•y.1)) j=∑ k:Fin 5,crossPencilQuadCoeffs x y j k*t^(k.val) := by
  simp_rw [quadMonomialPair_eval,crossPencil_eval]
  exact quarticProduct_eval _ _ _ _ _ _

theorem binary_quartic_relation (x y:RowVector K×RowVector K) :
    ∃ c:Fin 6→K,c≠0 ∧ ∀ t:K,∑ j,quadraticMonomials (rowCross3 (x.2-t•x.1) (y.2-t•y.1)) j*c j=0 := by
  classical
  let q:=crossPencilQuadCoeffs x y
  let f:(Fin 6→K)→ₗ[K](Fin 5→K):={
    toFun c k:=∑ j,q j k*c j
    map_add' a b:=by funext k;simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    map_smul' c a:=by funext k;simp [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm,Finset.mul_sum] }
  have hR:=Submodule.finrank_le f.range
  have hK:=LinearMap.finrank_range_add_finrank_ker f
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hR hK
  have hn:f.ker≠⊥:=by intro he;rw [he,finrank_bot] at hK;omega
  obtain ⟨c,hc,hc0⟩:=(Submodule.ne_bot_iff _).mp hn
  refine ⟨c,hc0,fun t=>?_⟩
  simp_rw [crossPencilQuadCoeffs_eval,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  calc
    _ = (∑ j,q j k*c j)*t^(k.val) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      change crossPencilQuadCoeffs x y j k*t^(k.val)*c j=crossPencilQuadCoeffs x y j k*c j*t^(k.val)
      ring
    _=0:=by change f c k*t^(k.val)=0;rw [show f c=0 from hc,Pi.zero_apply,zero_mul]

theorem rowCross3_zero_proportional (a b:RowVector K) (ha:a≠0) (h:rowCross3 a b=0) : b∈K∙a := by
  have hx(p r:Fin 3):a p*b r=a r*b p := by
    have h0:=sub_eq_zero.mp (congrFun h 0)
    have h1:=sub_eq_zero.mp (congrFun h 1)
    have h2:=sub_eq_zero.mp (congrFun h 2)
    change a 1*b 2=a 2*b 1 at h0
    change a 2*b 0=a 0*b 2 at h1
    change a 0*b 1=a 1*b 0 at h2
    fin_cases p <;> fin_cases r <;> first | rfl | exact h0 | exact h0.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm
  obtain ⟨c,hc⟩:=M3Pointcap.proportional_of_cross ha hx
  exact Submodule.mem_span_singleton.mpr ⟨c,(funext hc).symm⟩

theorem orthogonal_to_independent_pair_is_cross_line (r s w:RowVector K)
    (hrs:LinearIndependent K (![r,s]:Fin 2→RowVector K)) (hr:dotProduct r w=0) (hs:dotProduct s w=0) :
    w∈K∙rowCross3 r s := by
  have hr0:r≠0:=hrs.ne_zero (0:Fin 2)
  have hcross:rowCross3 r s≠0:=by
    intro hz
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (rowCross3_zero_proportional r s hr0 hz)
    exact (LinearIndependent.pair_iff' hr0).mp hrs c hc
  have he:rowCross3 (rowCross3 r s) w=0 := by
    have he':rowCross3 (rowCross3 r s) w=dotProduct r w•s-dotProduct s w•r:=by
      funext j
      fin_cases j <;> simp [rowCross3,dotProduct,Fin.sum_univ_succ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring
    rw [he',hr,hs,zero_smul,zero_smul,sub_zero]
  exact rowCross3_zero_proportional _ _ hcross he

theorem cross_pencils_force_quadratic
    {I:Type*} (x y:RowVector K×RowVector K) (t:I→K) (w:I→RowVector K)
    (hLI:∀ i,LinearIndependent K (![x.2-t i•x.1,y.2-t i•y.1]:Fin 2→RowVector K))
    (h0:∀ i,dotProduct (x.2-t i•x.1) (w i)=0)
    (h1:∀ i,dotProduct (y.2-t i•y.1) (w i)=0) :
    ∃ c:Fin 6→K,c≠0 ∧ ∀ i,∑ j,quadraticMonomials (w i) j*c j=0 := by
  obtain ⟨c,hc,hq⟩:=binary_quartic_relation x y
  refine ⟨c,hc,fun i=>?_⟩
  obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp (orthogonal_to_independent_pair_is_cross_line _ _ _ (hLI i) (h0 i) (h1 i))
  rw [←hr]
  simp_rw [quadraticMonomials_smul,mul_assoc,←Finset.mul_sum,hq, mul_zero]

#print axioms binary_quartic_relation
#print axioms cross_pencils_force_quadratic
end M3Foundation
