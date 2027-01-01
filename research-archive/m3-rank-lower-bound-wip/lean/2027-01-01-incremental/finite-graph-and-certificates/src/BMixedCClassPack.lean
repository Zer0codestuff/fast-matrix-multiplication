import BMixedCDEPack


/- SOURCE R09MixedCClass.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]

theorem rank_two_equal_pivot_row_difference (M:Matrix (Fin 6) (Fin 6) K) (h:M.rank≤2)
    (ρ σ i p c d:Fin 6) (g:K) (hg:g≠0) (hρ:M ρ p=g) (hσ:M σ p=g) (hi:M i p=0):
    (M ρ c-M σ c)*M i d-(M ρ d-M σ d)*M i c=0:=by
  have hh:=rank_two_minor_zero M h ρ σ i p c d
  rw [hρ,hσ,hi] at hh
  apply mul_left_cancel₀ hg
  linear_combination -hh

theorem rank_two_zero_pivot_rows (M:Matrix (Fin 6) (Fin 6) K) (h:M.rank≤2)
    (ρ i j p c d:Fin 6) (g:K) (hg:g≠0) (hρ:M ρ p=g) (hi:M i p=0) (hj:M j p=0):
    M i c*M j d-M i d*M j c=0:=by
  have hh:=rank_two_minor_zero M h ρ i j p c d
  rw [hρ,hi,hj] at hh
  apply mul_left_cancel₀ hg
  linear_combination hh

/-- The nonzero b, D=E=0 stratum is impossible by the rank-one quotient
under col3. The proof uses the actual row2-row5 difference. -/
theorem mixedC_quot_nonzero_b (p r a b c e:K) (hp1:p≠1) (hr:r≠0) (hb:b≠0)
    (h:(mixedMatrixC p r a b c e e e).rank≤2):False:=by
  let M:=mixedMatrixC p r a b c e e e
  let g:= -(p-1)*b
  have hg:g≠0:=mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp1)) hb
  have h2:M 2 3=g:=by simp [M,mixedMatrixC,zeroMatrix,g] <;>ring
  have h5:M 5 3=g:=by simp [M,mixedMatrixC,zeroMatrix,g] <;>ring
  have h0:M 0 3=0:=by simp [M,mixedMatrixC,zeroMatrix]
  have h3:M 3 3=0:=by simp [M,mixedMatrixC,zeroMatrix]
  have h4:M 4 3=0:=by simp [M,mixedMatrixC,zeroMatrix]
  by_cases hF:b-c=0
  · by_cases hG:b-a=0
    · have ha:a=b:=(sub_eq_zero.mp hG).symm
      have hc:c=b:=(sub_eq_zero.mp hF).symm
      have h24:=rank_two_equal_pivot_row_difference M h 2 5 4 3 2 4 g hg h2 h5 h4
      have h21:=rank_two_equal_pivot_row_difference M h 2 5 4 3 2 1 g hg h2 h5 h4
      simp [M,mixedMatrixC,zeroMatrix,ha,hc, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h24 h21
      have he0:b*((p-1)*b+e)=0:=by linear_combination -h24
      have he:e=-(p-1)*b:=by
        have hh:=(mul_eq_zero.mp he0).resolve_left hb
        linear_combination hh
      have he':e+(p-1)*b=0:=by rw [he];ring
      have hh:b*b=0:=by linear_combination -h21-r*b*he'
      exact (mul_ne_zero hb hb) hh
    · have h25:=rank_two_equal_pivot_row_difference M h 2 5 3 3 2 5 g hg h2 h5 h3
      have h15:=rank_two_equal_pivot_row_difference M h 2 5 3 3 1 5 g hg h2 h5 h3
      simp [M,mixedMatrixC,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h25 h15
      have ha0:a*(b-a)=0:=by linear_combination h25
      have ha:a=0:=(mul_eq_zero.mp ha0).resolve_right hG
      have he0:e*(b-a)=0:=by linear_combination -h15-p*(b-a)*ha
      have he:e=0:=(mul_eq_zero.mp he0).resolve_right hG
      have h34:=rank_two_zero_pivot_rows M h 2 3 4 3 2 5 g hg h2 h3 h4
      simp [M,mixedMatrixC,zeroMatrix,ha, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h34
      have hh:r*b*b=0:=by linear_combination h34
      exact (mul_ne_zero (mul_ne_zero hr hb) hb) hh
  · have h25:=rank_two_equal_pivot_row_difference M h 2 5 0 3 2 5 g hg h2 h5 h0
    have h15:=rank_two_equal_pivot_row_difference M h 2 5 0 3 1 5 g hg h2 h5 h0
    simp [M,mixedMatrixC,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h25 h15
    have ha0:a*(b-c)=0:=by linear_combination h25
    have ha:a=0:=(mul_eq_zero.mp ha0).resolve_right hF
    have he0:e*(b-c)=0:=by linear_combination -h15-p*(b-c)*ha
    have he:e=0:=(mul_eq_zero.mp he0).resolve_right hF
    have h04:=rank_two_zero_pivot_rows M h 2 0 4 3 2 5 g hg h2 h0 h4
    simp [M,mixedMatrixC,zeroMatrix,ha, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h04
    have hh:r*b*(b-c)=0:=by linear_combination h04
    exact (mul_ne_zero (mul_ne_zero hr hb) hF) hh

theorem mixedC_rank_class (p r a b c d e f:K) (hp:p≠0) (hr:r≠0) (hp1:p≠1) (hr1:r≠1)
    (h:(mixedMatrixC p r a b c d e f).rank≤2):MixedCRankClass p a b c d e f:=by
  by_cases hD:d-e=0
  · by_cases hE:e-f=0
    · have hd:d=e:=sub_eq_zero.mp hD
      have hf:f=e:=(sub_eq_zero.mp hE).symm
      subst d;subst f
      by_cases hb:b=0
      · subst b
        have he:mixedMatrixC p r a 0 c e e e=zeroMatrix p 1 r a 0 c e e e:=by ext i j;simp [mixedMatrixC]
        rw [he] at h
        rcases zeroRankClass_of_rank_le_two p 1 r a 0 c e e e hp one_ne_zero hr h with hR|hL|hB|hB|hZ
        · exact Or.inl hR
        · exact False.elim (hp1 hL.1)
        · exact Or.inl ⟨rfl,hB.2.1,hB.2.2.2.1,hB.2.2.2.2⟩
        · have hc:p*c=0:=by simpa using hB.2.1
          exact Or.inl ⟨rfl,(mul_eq_zero.mp hc).resolve_left hp,hB.2.2.2.1,hB.2.2.2.2⟩
        · exact Or.inr (Or.inr hZ.2)
      · exact False.elim (mixedC_quot_nonzero_b p r a b c e hp1 hr hb h)
    · exact Or.inr (Or.inl (mixedC_E_only p r a b c d e f hp hp1 hr hr1 h hD hE))
  · by_cases hE:e-f=0
    · exact Or.inl (mixedC_D_only p r a b c d e f hp1 hr h hD hE)
    · exact Or.inr (Or.inl (mixedC_DE_both p r a b c d e f hp1 hr h hD hE))

theorem mixedC_no_rank_one (p r a b c d e f:K) (hp:p≠0) (hr:r≠0) (hp1:p≠1) (hr1:r≠1)
    (h:(mixedMatrixC p r a b c d e f).rank≤1):a=0∧b=0∧c=0∧d=0∧e=0∧f=0:=by
  let M:=mixedMatrixC p r a b c d e f
  have H:=rank_one_minor_zero M h
  have hC:=mixedC_rank_class p r a b c d e f hp hr hp1 hr1 (h.trans (by decide))
  rcases hC with hR|hL|hZ
  · rcases hR with ⟨rfl,rfl,rfl,rfl⟩
    have he:mixedMatrixC p r a 0 0 d 0 0=zeroMatrix p 1 r a 0 0 d 0 0:=by ext i j;simp [mixedMatrixC]
    rw [he] at h
    exact zeroRank_one_only_zero p 1 r a 0 0 d 0 0 hp one_ne_zero hr h
  · rcases hL with ⟨hc,hd,he,hf⟩
    subst c;subst f
    have h01:=H 0 1 0 3
    have h34:=H 3 4 0 3
    simp [M,mixedMatrixC,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h01 h34
    have hE:r*e*e=0:=by linear_combination h01
    have he0:e=0:=by rcases mul_eq_zero.mp hE with h0|h1;exact (mul_eq_zero.mp h0).resolve_left hr;exact h1
    have hD:r*(d-e)*(d-e)=0:=by linear_combination -h34
    have hD0:d-e=0:=by rcases mul_eq_zero.mp hD with h0|h1;exact (mul_eq_zero.mp h0).resolve_left hr;exact h1
    have hd0:d=0:=(sub_eq_zero.mp hD0).trans he0
    have ha0:(p-1)*a=0:=by rw [hd0] at hd;linear_combination hd
    have hb0:(p-1)*b=0:=by rw [he0] at he;linear_combination he
    exact ⟨(mul_eq_zero.mp ha0).resolve_left (sub_ne_zero.mpr hp1),(mul_eq_zero.mp hb0).resolve_left (sub_ne_zero.mpr hp1),rfl,hd0,he0,rfl⟩
  · rcases hZ with ⟨ha,hb,hc,hd,hf⟩
    subst a;subst b;subst c;subst d;subst f
    have he:mixedMatrixC p r 0 0 0 e e e=zeroMatrix p 1 r 0 0 0 e e e:=by ext i j;simp [mixedMatrixC]
    rw [he] at h
    exact zeroRank_one_only_zero p 1 r 0 0 0 e e e hp one_ne_zero hr h
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedC_rank_class
#print axioms M3Graph.R09Loc.mixedC_no_rank_one
