import M2ScalarStructure

/-! Optimal scalar-direct-sum rigidity. If a length-eight exact
M2⊕scalar decomposition has a nonzero scalar coordinate in one
mode, its same-mode M2 projection is zero. Otherwise a first
substitution and a second independent scalar substitution kill
two labels while preserving M2, contradicting M2≥7. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M2Tape" => MatrixTape K (Fin 2) (Fin 2) (Fin 2) I

namespace M2ScalarDecomposition
variable (D:M2ScalarDecomposition (K:=K) (I:=I))

def doubleShift (p q:I):M2Tape:=⟨(D.firstShift p).U,fun i=>D.T.V i-D.b i • ((D.b q)⁻¹ • D.T.V q),D.T.W⟩

theorem doubleShift_exact (p q:I):(D.doubleShift p q).BrentExact:=by
  classical
  intro x y y' z z' x'
  have he (i:I):(D.doubleShift p q).U i x y*(D.doubleShift p q).V i y' z*(D.doubleShift p q).W i z' x'=
      (D.firstShift p).U i x y*D.T.V i y' z*D.T.W i z' x' -
      ((D.b q)⁻¹*D.T.V q y' z)*((D.firstShift p).U i x y*D.b i*D.T.W i z' x'):=by
    simp only [doubleShift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,D.firstShift_mixed p,mul_zero,sub_zero]
  exact D.firstShift_exact p x y y' z z' x'

theorem doubleShift_kills_second (p q:I) (hq:D.b q≠0):(D.doubleShift p q).V q=0:=by
  change D.T.V q-D.b q • ((D.b q)⁻¹ • D.T.V q)=0
  rw [smul_smul,mul_inv_cancel₀ hq,one_smul,sub_self]

theorem scalar_first_pure (hI:Fintype.card I≤8) (p:I) (hp:D.a p≠0):D.T.U p=0:=by
  classical
  by_contra hn
  have hxy:∃x y:Fin 2,D.T.U p x y≠0:=by
    by_contra! hz
    apply hn;ext x y;exact hz x y
  obtain ⟨x,y,hxy⟩:=hxy
  have hm:∑i,(D.firstShift p).U i x y*D.b i*D.c i≠0:=by
    rw [D.firstShift_scalar p x y]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero hp) hxy) D.scalar)
  have hex:∃q:I,q≠p ∧ D.b q≠0:=by
    by_contra! hz
    apply hm
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hjp:j=p
    · subst j;rw [D.firstShift_kills p hp];simp
    · simp [hz j hjp]
  obtain ⟨q,hqp,hq⟩:=hex
  let G:Finset I:=(Finset.univ.erase p).erase q
  have hm:=m2_nonzero_terms_card (D.doubleShift p q) (D.doubleShift_exact p q) G (by
    intro j hj
    have he:j=p∨j=q:=by
      by_contra! hn
      exact hj (Finset.mem_erase.mpr ⟨hn.2,Finset.mem_erase.mpr ⟨hn.1,Finset.mem_univ _⟩⟩)
    rcases he with he|he
    · rw [he];exact Or.inl (D.firstShift_kills p hp)
    · rw [he];exact Or.inr (Or.inl (D.doubleShift_kills_second p q hq)))
  have hqG:q∈Finset.univ.erase p:=Finset.mem_erase.mpr ⟨hqp,Finset.mem_univ _⟩
  rw [show G=(Finset.univ.erase p).erase q from rfl,Finset.card_erase_of_mem hqG,Finset.card_erase_of_mem (Finset.mem_univ p),Finset.card_univ] at hm
  omega

theorem scalar_second_pure (hI:Fintype.card I≤8) (p:I) (hp:D.b p≠0):D.T.V p=0:=D.rotate.scalar_first_pure hI p hp

theorem scalar_third_pure (hI:Fintype.card I≤8) (p:I) (hp:D.c p≠0):D.T.W p=0:=D.rotate.rotate.scalar_first_pure hI p hp

theorem optimal_scalar_unique (hI:Fintype.card I≤8):∃p:I,D.a p*D.b p*D.c p≠0∧
    ∀q:I,q≠p→D.a q=0∧D.b q=0∧D.c q=0:=by
  classical
  have hex:∃p:I,D.a p*D.b p*D.c p≠0:=by
    by_contra! hz
    exact D.scalar (by simp [hz])
  obtain ⟨p,hp⟩:=hex
  have ha:D.a p≠0:=fun he=>hp (by simp [he])
  have hu:=D.scalar_first_pure hI p ha
  refine ⟨p,hp,?_⟩
  intro q hqp
  have hcontr (hz:D.T.U q=0∨D.T.V q=0∨D.T.W q=0):False:=by
    let G:Finset I:=(Finset.univ.erase p).erase q
    have hm:=m2_nonzero_terms_card D.T D.exact G (by
      intro j hj
      have he:j=p∨j=q:=by
        by_contra! hn
        exact hj (Finset.mem_erase.mpr ⟨hn.2,Finset.mem_erase.mpr ⟨hn.1,Finset.mem_univ _⟩⟩)
      rcases he with rfl|rfl
      · exact Or.inl hu
      · exact hz)
    have hqG:q∈Finset.univ.erase p:=Finset.mem_erase.mpr ⟨hqp,Finset.mem_univ _⟩
    rw [show G=(Finset.univ.erase p).erase q from rfl,Finset.card_erase_of_mem hqG,Finset.card_erase_of_mem (Finset.mem_univ p),Finset.card_univ] at hm
    omega
  refine ⟨?_,?_,?_⟩
  · by_contra hn;exact hcontr (Or.inl (D.scalar_first_pure hI q hn))
  · by_contra hn;exact hcontr (Or.inr (Or.inl (D.scalar_second_pure hI q hn)))
  · by_contra hn;exact hcontr (Or.inr (Or.inr (D.scalar_third_pure hI q hn)))

end M2ScalarDecomposition
#print axioms M2ScalarDecomposition.doubleShift_exact
#print axioms M2ScalarDecomposition.scalar_first_pure
#print axioms M2ScalarDecomposition.optimal_scalar_unique
end M3TwoTriangle
