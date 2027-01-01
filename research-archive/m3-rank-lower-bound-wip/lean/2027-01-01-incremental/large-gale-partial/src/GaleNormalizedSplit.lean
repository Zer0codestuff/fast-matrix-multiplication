import GaleGroupSums

/-! Abstract normalized full-support Gale pair split from the X
corner alone. All coefficients are literal; the normal lam has no zero
entry. The only possible normalized dyads form two nonempty classes. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

noncomputable def normDyad (lam:J→K) (A B:J→Vec3 K) (i:J):Mat3 K:=
  (lam i)⁻¹ • dyad (A i) (B i)

theorem normDyad_entry (lam:J→K) (A B:J→Vec3 K) (i:J) (hlam:lam i≠0) (p q:Fin 3):
    lam i*normDyad lam A B i p q=A i p*B i q:=by
  simp [normDyad,dyad,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,←mul_assoc,hlam]

theorem normDyad_pair_line (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (A B:J→Vec3 K)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (i j:J):normDyad lam A B i-normDyad lam A B j∈K∙cornerD:=by
  classical
  obtain ⟨x,hx⟩:=hpair i j
  refine Submodule.mem_span_singleton.mpr ⟨F x 0,?_⟩
  rw [←hX x,hx]
  simp [normDyad,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,Pi.single_apply,ite_smul]

theorem normDyad_split (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (hlam:∀i,lam i≠0) (A B:J→Vec3 K) (base:J)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hz:∀x:X,∑ i:J,(α x i)*(lam i)=0)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hXne:∃x:X,F x 0≠0):
    ∃ G:Finset J,G.Nonempty∧(Finset.univ\G).Nonempty∧
      ∀i:J,normDyad lam A B i=
        if i∈G then normDyad lam A B base+(-trace02 (normDyad lam A B base)) • cornerD
        else normDyad lam A B base:=by
  classical
  let M:=normDyad lam A B
  let G:Finset J:=Finset.univ.filter (fun i=>M i≠M base)
  have he:∀i:J,M i=M base∨M i=M base+(-trace02 (M base)) • cornerD:=by
    intro i
    exact affine_corner_two_points _ _ (minor02_scaled_dyad _ _ _) (minor02_scaled_dyad _ _ _)
      (normDyad_pair_line α F lam A B hpair hX i base)
  have hG:∀i:J,M i=if i∈G then M base+(-trace02 (M base)) • cornerD else M base:=by
    intro i
    by_cases hi:i∈G
    · have hne:M i≠M base:=by simpa [G] using hi
      rw [if_pos hi];exact (he i).resolve_left hne
    · have heq:M i=M base:=by simpa [G] using hi
      rw [if_neg hi];exact heq
  have hn:G.Nonempty:=by
    by_contra hnone
    have hc:∀i:J,M i=M base:=by
      intro i
      by_contra hi
      exact hnone ⟨i,by simp [G,hi]⟩
    obtain ⟨x,hx⟩:=hXne
    apply hx
    have h00:=congrArg (fun V:Mat3 K=>V 0 0) (hX x)
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,dyad,Matrix.vecMulVec_apply,cornerD] at h00
    have hconv:∀i:J,α x i*(A i 0*B i 0)=M base 0 0*(α x i*lam i):=by
      intro i
      rw [←normDyad_entry lam A B i (hlam i) 0 0]
      change α x i*(lam i*M i 0 0)=_
      rw [hc i];ring
    calc
      F x 0=(∑ i:J,α x i*(A i 0*B i 0)):=by simpa using h00.symm
      _=∑ i:J,M base 0 0*(α x i*lam i):=Finset.sum_congr rfl (fun i _=>hconv i)
      _=M base 0 0*(∑ i:J,α x i*lam i):=by rw [Finset.mul_sum]
      _=0:=by rw [hz,mul_zero]
  have hc:(Finset.univ\G).Nonempty:=⟨base,by simp [G]⟩
  exact ⟨G,hn,hc,hG⟩

#print axioms normDyad_pair_line
#print axioms normDyad_split
end M3TwoTriangle
