import FourFixedLowPolynomialFactors
import FourFixedLowFactorFrame

/-! Projective polynomial factor frames for the pencil through four
fixed low directions. Either all high literal coordinate polynomials
live in a common two-dimensional bank, or there are at most four
projective configurations (the independent two swaps of the
linear numerator and denominator factors). -/
noncomputable section
namespace M3Integration
open Classical Module MvPolynomial M3Atoms
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype X]

abbrev PolyLine (K X:Type*) [Field K]:=MvPolynomial X K

def fourPencil0 (x:Fin 3→PolyLine K X):=x 1*(x 0-x 2)
def fourPencil1 (x:Fin 3→PolyLine K X):=x 2*(x 0-x 1)

theorem common_primitive_pencil_factors
    (f:J→Fin 3→PolyLine K X) (j0:J)
    (h0:∀j,fourPencil0 (f j)≠0) (h1:∀j,fourPencil1 (f j)≠0)
    (hHom:∀j p,(f j p).IsHomogeneous 1)
    (hNonconstant:∀u:K,fourPencil0 (f j0)≠C u*fourPencil1 (f j0))
    (hCross:∀j,fourPencil0 (f j)*fourPencil1 (f j0)=fourPencil1 (f j)*fourPencil0 (f j0)):
    ∃ (p q:PolyLine K X)(d:Nat)(g:J→PolyLine K X),p≠0∧q≠0∧(d=1∨d=2)∧
      p.IsHomogeneous d∧q.IsHomogeneous d∧PrimitiveVector (![p,q]:Fin 2→PolyLine K X)∧
      (∀j,g j≠0)∧(∀j,(g j).IsHomogeneous (2-d))∧
      (∀j,fourPencil0 (f j)=g j*p)∧(∀j,fourPencil1 (f j)=g j*q) := by
  have hP0(j:J):(fourPencil0 (f j)).IsHomogeneous 2:=(hHom j 1).mul ((hHom j 0).sub (hHom j 2))
  have hP1(j:J):(fourPencil1 (f j)).IsHomogeneous 2:=(hHom j 2).mul ((hHom j 0).sub (hHom j 1))
  obtain ⟨g0,p,q,d,hg0,hp,hq,hd,hPh,hQh,hprim,he0,he1⟩:=primitive_quadratic_pair
    _ _ (h0 j0) (h1 j0) (hP0 j0) (hP1 j0) hNonconstant
  have hPair:(![p,q]:Fin 2→PolyLine K X)≠0:=by intro hz;exact hp (congrFun hz 0)
  have hEx(j:J):∃g:PolyLine K X,fourPencil0 (f j)=g*p∧fourPencil1 (f j)=g*q:=by
    have hcross':fourPencil0 (f j)*q=fourPencil1 (f j)*p:=by
      apply mul_left_cancel₀ hg0
      have hh:=hCross j
      rw [he0,he1] at hh
      calc
        _=fourPencil0 (f j)*(g0*q):=by ring
        _=fourPencil1 (f j)*(g0*p):=hh
        _=_:=by ring
    obtain ⟨g,hg⟩:=primitiveVector_proportional (![p,q]:Fin 2→PolyLine K X)
      ![fourPencil0 (f j),fourPencil1 (f j)] hPair hprim (by
        intro i k
        fin_cases i <;> fin_cases k
        · rfl
        · change p*fourPencil1 (f j)=q*fourPencil0 (f j)
          simpa [mul_comm] using hcross'.symm
        · change q*fourPencil0 (f j)=p*fourPencil1 (f j)
          simpa [mul_comm] using hcross'
        · rfl)
    exact ⟨g,hg 0,hg 1⟩
  choose g hg using hEx
  have hg0(j:J):g j≠0:=by intro hz;exact h0 j (by rw [(hg j).1,hz,zero_mul])
  have hGh(j:J):(g j).IsHomogeneous (2-d):=by
    have hh:(g j*p).IsHomogeneous 2:=(hg j).1 ▸ hP0 j
    obtain ⟨hG,_⟩:=homogeneous_factors (hg0 j) hp hh
    have hDeg:=hh.totalDegree (mul_ne_zero (hg0 j) hp)
    rw [totalDegree_mul_of_isDomain (hg0 j) hp,hPh.totalDegree hp] at hDeg
    rwa [show 2-d=(g j).totalDegree by omega]
  exact ⟨p,q,d,g,hp,hq,hd,hPh,hQh,hprim,hg0,hGh,fun j=>(hg j).1,fun j=>(hg j).2⟩

theorem primitive_linear_pair_independent (p q:PolyLine K X) (hp:p≠0) (hq:q≠0)
    (hP:p.IsHomogeneous 1) (hprim:PrimitiveVector (![p,q]:Fin 2→PolyLine K X)):
    LinearIndependent K (![p,q]:Fin 2→PolyLine K X) := by
  apply (LinearIndependent.pair_iff' hp).mpr
  intro a he
  have hdiv:p∣q:=⟨C a,by rw [←he,Algebra.smul_def,MvPolynomial.algebraMap_eq,mul_comm]⟩
  have hu:IsUnit p:=hprim p (by intro j;fin_cases j <;> first | exact dvd_rfl | exact hdiv)
  have hh:p.totalDegree=0:=by
    obtain ⟨u,rfl⟩:=hu
    have h0:(u:MvPolynomial X K)≠0:=Units.ne_zero _
    have h1:((u⁻¹:Units (MvPolynomial X K)):MvPolynomial X K)≠0:=Units.ne_zero _
    have hd:=totalDegree_mul_of_isDomain h0 h1
    have hprod:(u:MvPolynomial X K)*(↑u⁻¹:MvPolynomial X K)=1:=by simp
    rw [hprod,totalDegree_one] at hd
    omega
  rw [hP.totalDegree hp] at hh
  omega

theorem four_pencil_degree_one_bank
    (f:J→Fin 3→PolyLine K X) (p q:PolyLine K X) (g:J→PolyLine K X)
    (hp:p≠0) (hq:q≠0) (hPh:p.IsHomogeneous 1) (hQh:q.IsHomogeneous 1)
    (hprim:PrimitiveVector (![p,q]:Fin 2→PolyLine K X))
    (hg:∀j,g j≠0) (hGh:∀j,(g j).IsHomogeneous 1)
    (hHom:∀j k,(f j k).IsHomogeneous 1)
    (h0:∀j,fourPencil0 (f j)≠0) (h1:∀j,fourPencil1 (f j)≠0)
    (he0:∀j,fourPencil0 (f j)=g j*p) (he1:∀j,fourPencil1 (f j)=g j*q):
    ∀j k,f j k∈K∙p⊔K∙q := by
  intro j k
  have h0':f j 1≠0∧f j 0-f j 2≠0:=by exact mul_ne_zero_iff.mp (h0 j)
  have h1':f j 2≠0∧f j 0-f j 1≠0:=by exact mul_ne_zero_iff.mp (h1 j)
  have hP:∃ a b:K,a≠0∧b≠0∧((f j 1=a • p∧f j 0-f j 2=b • g j)∨(f j 1=b • g j∧f j 0-f j 2=a • p)) := by
    have hh: f j 1*(f j 0-f j 2)=C (1:K)*p*g j:=by simpa [fourPencil0,mul_comm] using he0 j
    rcases linear_product_matching _ _ p (g j) h0'.1 h0'.2 hp (hg j) (hHom j 1)
      ((hHom j 0).sub (hHom j 2)) hPh (hGh j) 1 one_ne_zero hh with h|h
    · obtain ⟨a,b,ha,hb,h0,h1⟩:=h
      exact ⟨a,b,ha,hb,Or.inl ⟨by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0,by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1⟩⟩
    · obtain ⟨b,a,hb,ha,h0,h1⟩:=h
      exact ⟨a,b,ha,hb,Or.inr ⟨by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0,by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1⟩⟩
  have hQ:∃ a b:K,a≠0∧b≠0∧((f j 2=a • q∧f j 0-f j 1=b • g j)∨(f j 2=b • g j∧f j 0-f j 1=a • q)) := by
    have hh: f j 2*(f j 0-f j 1)=C (1:K)*q*g j:=by simpa [fourPencil1,mul_comm] using he1 j
    rcases linear_product_matching _ _ q (g j) h1'.1 h1'.2 hq (hg j) (hHom j 2)
      ((hHom j 0).sub (hHom j 1)) hQh (hGh j) 1 one_ne_zero hh with h|h
    · obtain ⟨a,b,ha,hb,h0,h1⟩:=h
      exact ⟨a,b,ha,hb,Or.inl ⟨by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0,by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1⟩⟩
    · obtain ⟨b,a,hb,ha,h0,h1⟩:=h
      exact ⟨a,b,ha,hb,Or.inr ⟨by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h0,by simpa [Algebra.smul_def,MvPolynomial.algebraMap_eq] using h1⟩⟩
  obtain ⟨a,b,ha,hb,hP⟩:=hP
  obtain ⟨c,d,hc,hd,hQ⟩:=hQ
  have hh:=shared_linear_factor_frame p q (g j) (f j 0) (f j 1) (f j 2)
    (primitive_linear_pair_independent p q hp hq hPh hprim) a b c d ha hb hc hd hP hQ
  fin_cases k <;> first | exact hh.1 | exact hh.2.1 | exact hh.2.2

set_option pp.fullNames true
#print axioms common_primitive_pencil_factors
#print axioms primitive_linear_pair_independent
#print axioms four_pencil_degree_one_bank
end M3Integration
