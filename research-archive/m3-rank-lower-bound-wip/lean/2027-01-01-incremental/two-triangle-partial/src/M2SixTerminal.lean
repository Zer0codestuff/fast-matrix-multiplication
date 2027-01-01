import M2SixBasis

/-! Each complementary coefficient can see only two of the four
literal dual tests by total isotropy for det's polar form. Their
supports cover the four tests disjointly. This forces a native
two-dimensional test space supported on three labels. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M2Tape" => MatrixTape K (Fin 2) (Fin 2) (Fin 2) I

namespace M2FourBasis
variable {T:MatrixTape K (Fin 2) (Fin 2) (Fin 2) I}
variable (B:M2FourBasis T)

noncomputable def hit (k:I):Finset ↥(B.G):=by
  classical
  exact Finset.univ.filter fun i=>T.gamma (B.A i) k≠0

theorem hit_iff (k:I) (i:↥(B.G)):i∈B.hit k↔T.gamma (B.A i) k≠0:=by
  classical
  simp [hit]

theorem hit_cap (h:T.BrentExact) (hI:Fintype.card I=6) (k:I) (hk:k∈B.extras):(B.hit k).card≤2:=by
  classical
  apply m2_polar_card B.A (B.hit k) (B.li.comp _ Subtype.val_injective)
  intro i hi j hj
  by_cases hij:i=j
  · subst j
    exact m2_polar_self _ (B.old_test_det_zero h hI i)
  · have hc₁: T.gamma (B.A i) k≠0:=(B.hit_iff k i).mp hi
    have hc₂: T.gamma (B.A j) k≠0:=(B.hit_iff k j).mp hj
    exact m2_polar_of_three_det_zero _ _ _ (div_ne_zero hc₁ hc₂)
      (B.old_test_det_zero h hI i) (B.old_test_det_zero h hI j)
      (B.swapped_test_det_zero h hI i j hij k hk hc₂)

theorem hit_cover (h:T.BrentExact) (hI:Fintype.card I=6):
    ∃k l:I,k≠l∧B.extras={k,l}∧(B.hit k).card=2∧(B.hit l).card=2∧Disjoint (B.hit k) (B.hit l):=by
  classical
  obtain ⟨k,l,hkl,hExtras⟩:=Finset.card_eq_two.mp (B.extras_card hI)
  have hk:k∈B.extras:=by simp [hExtras]
  have hl:l∈B.extras:=by simp [hExtras]
  have hk2:=B.hit_cap h hI k hk
  have hl2:=B.hit_cap h hI l hl
  have hu:B.hit k∪B.hit l=Finset.univ:=by
    ext i
    simp only [Finset.mem_univ,iff_true]
    obtain ⟨j,hj,hij⟩:=B.old_test_hits_extra h i
    rw [hExtras] at hj
    rcases (Finset.mem_insert.mp hj) with he|hj
    · rw [he] at hij
      exact Finset.mem_union.mpr (Or.inl ((B.hit_iff k i).mpr hij))
    · have he:j=l:=Finset.mem_singleton.mp hj
      subst j
      exact Finset.mem_union.mpr (Or.inr ((B.hit_iff l i).mpr hij))
  have hcount:=Finset.card_union_add_card_inter (B.hit k) (B.hit l)
  rw [hu,Finset.card_univ,Fintype.card_coe,B.card] at hcount
  have hzero:(B.hit k∩B.hit l).card=0:=by omega
  have hd:Disjoint (B.hit k) (B.hit l):=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hzero)
  exact ⟨k,l,hkl,hExtras,by omega,by omega,hd⟩

include B in
theorem m2_six_basis_impossible (h:T.BrentExact) (hI:Fintype.card I=6):False:=by
  classical
  obtain ⟨k,l,hkl,hExtras,hk2,hl2,hd⟩:=B.hit_cover h hI
  obtain ⟨i,j,hij,hpair⟩:=Finset.card_eq_two.mp hk2
  have hi:i∈B.hit k:=by simp [hpair]
  have hj:j∈B.hit k:=by simp [hpair]
  let G:Finset I:={i.val,j.val,k}
  have hG:G.card≤3:=Finset.card_le_three
  have hsupport (p:↥(B.G)) (hp:p∈B.hit k) (hp':p=i∨p=j) (q:I) (hq:q∉G):T.gamma (B.A p) q=0:=by
    by_cases hqG:q∈B.G
    · apply B.old_value_other p q hqG
      intro he
      rcases hp' with rfl|rfl <;>exact hq (by simp [G,he])
    · have hqE:q∈B.extras:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hqG⟩
      rw [hExtras] at hqE
      rcases Finset.mem_insert.mp hqE with he|hqE
      · exact False.elim (hq (by simp [G,he]))
      · have he:q=l:=Finset.mem_singleton.mp hqE
        subst q
        by_contra hn
        exact (Finset.disjoint_left.mp hd hp) ((B.hit_iff l p).mpr hn)
  have hpairLI:LinearIndependent K (![B.A i,B.A j]:Fin 2→Mat2 K):=by
    have hni:Function.Injective (![i,j]:Fin 2→↥(B.G)):=by
      intro x y he
      fin_cases x <;>fin_cases y <;>simp_all
    have he:(![B.A i,B.A j]:Fin 2→Mat2 K)=B.A ∘ (![i,j]:Fin 2→↥(B.G)):=by
      funext a;fin_cases a <;>rfl
    rw [he]
    exact B.li.comp _ hni
  exact m2_support_pair_impossible h (B.A i) (B.A j) hpairLI G
    (hsupport i hi (Or.inl rfl)) (hsupport j hj (Or.inr rfl)) hG

end M2FourBasis

theorem m2_six_impossible (T:M2Tape) (h:T.BrentExact) (hI:Fintype.card I=6):False:=
  (m2FourBasis T h).m2_six_basis_impossible h hI

theorem m2_exact_rank_ge_seven (r:ℕ) (T:MatrixTape K (Fin 2) (Fin 2) (Fin 2) (Fin r)) (h:T.BrentExact):7≤r:=by
  by_contra! hn
  obtain ⟨S,hS⟩:=h.padTo (show r≤6 by omega)
  exact m2_six_impossible S hS (by decide)

theorem m2_exact_card_ge_seven (T:M2Tape) (h:T.BrentExact):7≤Fintype.card I:=by
  exact m2_exact_rank_ge_seven _ (T.reindex (Fintype.equivFin I).symm) (h.reindex _)

theorem m2_nonzero_terms_card (T:M2Tape) (h:T.BrentExact) (G:Finset I)
    (hz:∀i∉G,T.U i=0∨T.V i=0∨T.W i=0):7≤G.card:=by
  classical
  have hh:(T.onFinset G).BrentExact:=h.onFinset G (by
    intro i hi p q q' s s' p'
    rcases hz i hi with he|he|he <;>simp [he])
  have he:=m2_exact_card_ge_seven (T.onFinset G) hh
  rwa [Fintype.card_coe] at he

#print axioms M2FourBasis.hit_cap
#print axioms M2FourBasis.hit_cover
#print axioms m2_six_impossible
#print axioms m2_exact_rank_ge_seven
#print axioms m2_exact_card_ge_seven
#print axioms m2_nonzero_terms_card
end M3TwoTriangle
