import BMixedBDEPack


/- SOURCE R09MixedBClass.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
def mixedBQuot (p q a b c e:K):Matrix (Fin 6) (Fin 3) K:=rowQuot3 (mixedMatrixB p q a b c e e (q*e)) p

theorem mixedBQuot_minors (p q a b c e:K) (h:(mixedMatrixB p q a b c e e (q*e)).rank≤2)
    (hn:q*b-c≠0∨b-a≠0) (i j:Fin 6) (k l:Fin 3):
    mixedBQuot p q a b c e i k*mixedBQuot p q a b c e j l-
      mixedBQuot p q a b c e i l*mixedBQuot p q a b c e j k=0:=by
  rcases hn with hF|hG
  · apply rowQuot3_minors _ _ h 0
    · simpa [mixedMatrixB,zeroMatrix] using hF
    · simp [mixedMatrixB,zeroMatrix]
    · simp [mixedMatrixB,zeroMatrix]
    · simp [mixedMatrixB,zeroMatrix] <;>ring
  · apply rowQuot3_minors _ _ h 3
    · simpa [mixedMatrixB,zeroMatrix,sub_eq_add_neg,add_comm] using hG
    · simp [mixedMatrixB,zeroMatrix]
    · simp [mixedMatrixB,zeroMatrix]
    · simp [mixedMatrixB,zeroMatrix] <;>ring

theorem mixedB_quot (p q a b c e:K) (hp:p≠0) (hq:q≠0) (hp1:p≠1) (hq1:q≠1)
    (h:(mixedMatrixB p q a b c e e (q*e)).rank≤2) (hn:q*b-c≠0∨b-a≠0):
    MixedBRankClass p q a b c e e (q*e):=by
  have H:=mixedBQuot_minors p q a b c e h hn
  have hp0:p-1≠0:=sub_ne_zero.mpr hp1
  have hq0:q-1≠0:=sub_ne_zero.mpr hq1
  by_cases hb:b=0
  · subst b
    by_cases ha:a=0
    · subst a
      have hc:c≠0:=by intro he;subst c;simp at hn
      have h24:=H 2 4 0 2
      have h21:=H 2 1 0 1
      simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h24 h21
      have hpc:p*c+(q-1)*e=0:=by
        by_cases he:e=0
        · subst e
          have hh:(q*(p*c))*(p*c)=0:=by linear_combination h21
          exact False.elim ((mul_ne_zero (mul_ne_zero hq (mul_ne_zero hp hc)) (mul_ne_zero hp hc)) hh)
        · have hh:q*(p*c+(q-1)*e)*e=0:=by linear_combination h24
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right he)).resolve_left hq
      have h54:=H 5 4 0 2
      simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h54
      have he:e*e=0:=by linear_combination h54-e*hpc
      have he0:e=0:=(mul_eq_zero.mp he).elim id id
      rw [he0] at hpc
      have hh:p*c=0:=by simpa using hpc
      exact False.elim (hc ((mul_eq_zero.mp hh).resolve_left hp))
    · have h45:=H 4 5 1 2
      simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h45
      have he0:a*e=0:=by linear_combination -h45
      have he:e=0:=(mul_eq_zero.mp he0).resolve_left ha
      subst e
      have h15:=H 1 5 1 2
      simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h15
      have hh:p*a*(p-1)*(c-(q-1)*a)=0:=by linear_combination h15
      have hc:c=(q-1)*a:=sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero hp ha) hp0))
      have hc0:c≠0:=hc.symm ▸ mul_ne_zero hq0 ha
      have h25:=H 2 5 0 1
      simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h25
      have hcontra:q*p*c*a=0:=by linear_combination h25
      exact False.elim ((mul_ne_zero (mul_ne_zero (mul_ne_zero hq hp) hc0) ha) hcontra)
  · have h25:=H 2 5 1 2
    simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h25
    have haz:q*(p-1)*b*a=0:=by linear_combination h25
    have ha:a=0:=(mul_eq_zero.mp haz).resolve_left (mul_ne_zero (mul_ne_zero hq hp0) hb)
    subst a
    have h45:=H 4 5 1 2
    simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h45
    have hez:b*e=0:=by linear_combination h45
    have he:e=0:=(mul_eq_zero.mp hez).resolve_left hb
    subst e
    have h12:=H 1 2 0 2
    simp [mixedBQuot,rowQuot3,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h12
    have hh:p*q*(p-1)*(b-c)*((p-1)*b-p*c)=0:=by linear_combination -h12
    have hroot:(b-c)=0∨(p-1)*b-p*c=0:=by
      rcases mul_eq_zero.mp hh with h0|h1
      · exact Or.inl ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hp hq) hp0))
      · exact Or.inr h1
    rcases hroot with h0|h1
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,(sub_eq_zero.mp h0).symm,rfl,rfl,by simp⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,(sub_eq_zero.mp h1).symm,rfl,rfl,by simp⟩)))

theorem mixedB_allzero (p q b e:K) (hq:q≠0) (h:(mixedMatrixB p q b b (q*b) e e (q*e)).rank≤2):b=0:=by
  by_contra hb
  let M:=mixedMatrixB p q b b (q*b) e e (q*e)
  have h254:=rank_two_minor_zero M h 2 5 4 2 5 4
  simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h254
  have hh:q*b*b*((p-1)*b+e)=0:=by linear_combination -h254
  have he: (p-1)*b+e=0:=(mul_eq_zero.mp hh).resolve_left (mul_ne_zero (mul_ne_zero hq hb) hb)
  have h251:=rank_two_minor_zero M h 2 5 4 2 5 1
  simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at h251
  have hh':q*q*b*b*b=0:=by linear_combination -h251-q*q*b*b*he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq hq) hb) hb) hb) hh'

theorem mixedB_rank_class (p q a b c d e f:K) (hp:p≠0) (hq:q≠0) (hp1:p≠1) (hq1:q≠1)
    (h:(mixedMatrixB p q a b c d e f).rank≤2):MixedBRankClass p q a b c d e f:=by
  by_cases hD:d-e=0
  · by_cases hE:q*e-f=0
    · have hd:d=e:=sub_eq_zero.mp hD
      have hf:f=q*e:=(sub_eq_zero.mp hE).symm
      subst d;subst f
      by_cases hFG:q*b-c≠0∨b-a≠0
      · exact mixedB_quot p q a b c e hp hq hp1 hq1 h hFG
      · push_neg at hFG
        have ha:a=b:=(sub_eq_zero.mp hFG.2).symm
        have hc:c=q*b:=(sub_eq_zero.mp hFG.1).symm
        subst a;subst c
        have hb:=mixedB_allzero p q b e hq h
        subst b
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,by simp,rfl,rfl⟩)))
    · exact False.elim (mixedB_E_only p q a b c d e f h hD hE)
  · by_cases hE:q*e-f=0
    · exact Or.inr (Or.inl (mixedB_D_only p q a b c d e f hq hq1 h hD hE))
    · exact Or.inl (mixedB_DE_both p q a b c d e f h hD hE)

theorem mixedB_no_rank_one (p q a b c d e f:K) (hp:p≠0) (hq:q≠0) (hp1:p≠1) (hq1:q≠1)
    (h:(mixedMatrixB p q a b c d e f).rank≤1):a=0∧b=0∧c=0∧d=0∧e=0∧f=0:=by
  let M:=mixedMatrixB p q a b c d e f
  have H:=rank_one_minor_zero M h
  have hC:=mixedB_rank_class p q a b c d e f hp hq hp1 hq1 (h.trans (by decide))
  rcases hC with hC|hC|hC|hC|hC
  · rcases hC with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have hh:=H 3 5 0 3
    simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
    have hd:d*d=0:=by linear_combination hh
    have hd':d=0:=(mul_eq_zero.mp hd).elim id id
    exact ⟨rfl,rfl,rfl,hd',rfl,by simp [hd']⟩
  · rcases hC with ⟨rfl,rfl,rfl,rfl,rfl⟩
    have hh:=H 3 5 0 3
    simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
    have ha:((p-1)*a)*((p-1)*a)=0:=by linear_combination hh
    have ha0: (p-1)*a=0:=(mul_eq_zero.mp ha).elim id id
    have ha':a=0:=(mul_eq_zero.mp ha0).resolve_left (sub_ne_zero.mpr hp1)
    exact ⟨ha',rfl,rfl,by simp [ha'],rfl,rfl⟩
  · rcases hC with ⟨ha,hc,hd,he,hf⟩
    subst a;subst c;subst d;subst e;subst f
    have hh:=H 3 5 2 5
    simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
    have hb:b*b=0:=by linear_combination hh
    have hb':b=0:=(mul_eq_zero.mp hb).elim id id
    exact ⟨rfl,hb',hb',rfl,rfl,rfl⟩
  · rcases hC with ⟨ha,hc,hd,he,hf⟩
    subst a;subst d;subst e;subst f
    have hh:=H 3 5 2 5
    simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
    have hb:b*b=0:=by linear_combination hh
    have hb':b=0:=(mul_eq_zero.mp hb).elim id id
    subst b
    have hc':p*c=0:=by simpa using hc
    exact ⟨rfl,rfl,(mul_eq_zero.mp hc').resolve_left hp,rfl,rfl,rfl⟩
  · rcases hC with ⟨ha,hb,hc,hd,hf⟩
    subst a;subst b;subst c;subst d;subst f
    have hh:=H 5 4 1 4
    simp [M,mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh
    have he:q*e*e=0:=by linear_combination hh
    have he0:e=0:=by
      rcases mul_eq_zero.mp he with h0|h1
      · exact (mul_eq_zero.mp h0).resolve_left hq
      · exact h1
    exact ⟨rfl,rfl,rfl,he0,he0,by simp [he0]⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedB_rank_class
#print axioms M3Graph.R09Loc.mixedB_no_rank_one
