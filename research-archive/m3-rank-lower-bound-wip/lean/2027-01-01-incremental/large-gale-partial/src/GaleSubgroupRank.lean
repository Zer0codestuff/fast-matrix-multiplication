import GaleCornerMoments

/-! The three physical corner coordinates X,Y,K factor through
the coefficient restriction to each of the two Gale subclasses.
Consequently their joint rank is at most the size of either class.
This is the simplified X≠0 dimension argument, in a generic
linear-algebra context. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Native
open scoped Matrix BigOperators
variable {K X J:Type*} [Field K] [Fintype J] [DecidableEq J]
variable [AddCommGroup X] [Module K X] [FiniteDimensional K X]

theorem projected_rank_le_part (F:X→ₗ[K](Fin 3→K)) (α:X→ₗ[K](J→K))
    (G:Finset J) (g:J→Fin 3→K)
    (h:∀x:X,F x=∑ i∈G,α x i • g i):
    Module.finrank K F.range≤G.card:=by
  classical
  let f:{i // i∈G}→Fin 3→K:=fun i=>g i
  have hle:F.range≤(bankMap f).range:=by
    rintro y ⟨x,rfl⟩
    refine ⟨fun i=>α x i,?_⟩
    change (∑ i:{i // i∈G},α x i • g i)=F x
    rw [h x]
    exact (Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:J=>α x i • g i)).symm
  have hr:=LinearMap.finrank_range_le (bankMap (K:=K) f)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hr
  exact (Submodule.finrank_mono hle).trans hr

theorem gale_X_split_factor (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (hlam:∀i,lam i≠0) (A B:J→Vec3 K) (base:J)
    (hA:∀i,A i 0≠0) (hB:∀i,B i 0≠0) (c d:J→K)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hz:∀x:X,∑ i:J,(α x i)*(lam i)=0)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hY:∀x:X,(∑ i:J,(α x i*c i) • A i)=F x 1 • (![0,0,1]:Vec3 K))
    (hK:∀x:X,(∑ i:J,(α x i*d i) • B i)=F x 2 • (![0,0,1]:Vec3 K))
    (hXne:∃x:X,F x 0≠0):
    ∃ G:Finset J,G.Nonempty∧(Finset.univ\G).Nonempty∧
      ∃g₁ g₀:J→Fin 3→K,
        (∀x:X,F x=∑ i∈G,α x i • g₁ i)∧
        ∀x:X,F x=∑ i∈Finset.univ\G,α x i • g₀ i:=by
  classical
  obtain ⟨G,hG,hGc,hM⟩:=normDyad_split α F lam hlam A B base hpair hz hX hXne
  obtain ⟨b, hb⟩:=hG
  let t:K:=-trace02 (normDyad lam A B base)
  let a₀:=A base 2/A base 0
  let a₁:=A b 2/A b 0
  let b₀:=B base 2/B base 0
  let b₁:=B b 2/B b 0
  have hr:∀i:J,
      A i 2/A i 0=(if i∈G then a₁ else a₀)∧
      B i 2/B i 0=(if i∈G then b₁ else b₀):=by
    intro i
    by_cases hi:i∈G
    · have he:normDyad lam A B i=normDyad lam A B b:=by
        rw [hM i,hM b,if_pos hi,if_pos hb]
      have hh:=equal_scaled_dyad_ratios (lam i)⁻¹ (lam b)⁻¹ (A i) (B i) (A b) (B b)
        (inv_ne_zero (hlam i)) (inv_ne_zero (hlam b)) (hA i) (hB i) (hA b) (hB b) he
      simpa only [if_pos hi,a₁,b₁] using hh
    · have he:normDyad lam A B i=normDyad lam A B base:=by rw [hM i,if_neg hi]
      have hh:=equal_scaled_dyad_ratios (lam i)⁻¹ (lam base)⁻¹ (A i) (B i) (A base) (B base)
        (inv_ne_zero (hlam i)) (inv_ne_zero (hlam base)) (hA i) (hB i) (hA base) (hB base) he
      simpa only [if_neg hi,a₀,b₀] using hh
  have hX' (x:X):F x 0=t*∑ i∈G,α x i*lam i∧
      F x 0=(-t)*∑ i∈Finset.univ\G,α x i*lam i:=
    two_group_X_moments G (α x) lam hlam A B base t (F x 0) hM (hz x) (hX x)
  have hY' (x:X):F x 1=(a₁-a₀)*∑ i∈G,α x i*c i*A i 0∧
      F x 1=(a₀-a₁)*∑ i∈Finset.univ\G,α x i*c i*A i 0:=
    two_group_vector_moments G (α x) c A hA a₀ a₁ (F x 1) (fun i=>(hr i).1) (hY x)
  have hK' (x:X):F x 2=(b₁-b₀)*∑ i∈G,α x i*d i*B i 0∧
      F x 2=(b₀-b₁)*∑ i∈Finset.univ\G,α x i*d i*B i 0:=
    two_group_vector_moments G (α x) d B hB b₀ b₁ (F x 2) (fun i=>(hr i).2) (hK x)
  refine ⟨G,⟨b,hb⟩,hGc,
    (fun i=>![t*lam i,(a₁-a₀)*c i*A i 0,(b₁-b₀)*d i*B i 0]),
    (fun i=>![(-t)*lam i,(a₀-a₁)*c i*A i 0,(b₀-b₁)*d i*B i 0]),?_,?_⟩
  · intro x;funext j;fin_cases j
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change F x (0:Fin 3)=∑ i∈G,α x i*(t*lam i)
      rw [(hX' x).1,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change F x (1:Fin 3)=∑ i∈G,α x i*((a₁-a₀)*c i*A i 0)
      rw [(hY' x).1,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change F x (2:Fin 3)=∑ i∈G,α x i*((b₁-b₀)*d i*B i 0)
      rw [(hK' x).1,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
  · intro x;funext j;fin_cases j
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change F x (0:Fin 3)=∑ i∈Finset.univ\G,α x i*((-t)*lam i)
      rw [(hX' x).2,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change F x (1:Fin 3)=∑ i∈Finset.univ\G,α x i*((a₀-a₁)*c i*A i 0)
      rw [(hY' x).2,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      change F x (2:Fin 3)=∑ i∈Finset.univ\G,α x i*((b₀-b₁)*d i*B i 0)
      rw [(hK' x).2,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro i hi;ring

theorem gale_X_split_rank (α:X→ₗ[K](J→K)) (F:X→ₗ[K](Fin 3→K))
    (lam:J→K) (hlam:∀i,lam i≠0) (A B:J→Vec3 K) (base:J)
    (hA:∀i,A i 0≠0) (hB:∀i,B i 0≠0) (c d:J→K)
    (hpair:∀i j:J,∃x:X,α x=Pi.single i (lam i)⁻¹-Pi.single j (lam j)⁻¹)
    (hz:∀x:X,∑ i:J,(α x i)*(lam i)=0)
    (hX:∀x:X,(∑ i:J,α x i • dyad (A i) (B i))=F x 0 • cornerD)
    (hY:∀x:X,(∑ i:J,(α x i*c i) • A i)=F x 1 • (![0,0,1]:Vec3 K))
    (hK:∀x:X,(∑ i:J,(α x i*d i) • B i)=F x 2 • (![0,0,1]:Vec3 K))
    (hXne:∃x:X,F x 0≠0):
    ∃ G:Finset J,G.Nonempty∧(Finset.univ\G).Nonempty∧
      Module.finrank K F.range≤G.card∧Module.finrank K F.range≤(Finset.univ\G).card:=by
  obtain ⟨G,hG,hGc,g₁,g₀,h₁,h₀⟩:=
    gale_X_split_factor α F lam hlam A B base hA hB c d hpair hz hX hY hK hXne
  exact ⟨G,hG,hGc,projected_rank_le_part F α G g₁ h₁,
    projected_rank_le_part F α (Finset.univ\G) g₀ h₀⟩

#print axioms projected_rank_le_part
#print axioms gale_X_split_factor
#print axioms gale_X_split_rank
end M3TwoTriangle
