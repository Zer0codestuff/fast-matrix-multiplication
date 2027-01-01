import SingularAlignedNet
import Mathlib.Tactic.FinCases
/-! Derivation of the aligned singular net from one rank-two symmetrizer,
without normalizing the binary quadratic forms a second time. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K] [Infinite K]

def rankTwoRef : Mat3 K := !![1,0,0;0,1,0;0,0,0]

def EntrySymmetrizer (Q : Fin 3→Mat3 K) (T : Mat3 K) : Prop :=
    ∀ u v w : Fin 3, (∑ a, Q a u v*T a w) = ∑ a,Q a w v*T a u

theorem singular_rankTwoRef_coeffs (N : Submodule K (Mat3 K))
    (href : rankTwoRef∈N) (hs : ∀ T∈N,T.det=0) (T : Mat3 K) (hT : T∈N) :
    T 2 2=0 ∧ T 2 0*T 0 2+T 2 1*T 1 2=0 := by
  classical
  obtain ⟨r,hr0,hr1⟩ : ∃ r : K,r≠0∧r≠1 := by
    obtain ⟨r,_,hr⟩ := Set.infinite_univ.exists_notMem_finset ({0,1}:Finset K)
    exact ⟨r,by simpa using hr⟩
  have he (s : K) : s*T 2 2+s^2*(T 2 2*(T 0 0+T 1 1)-
      (T 2 0*T 0 2+T 2 1*T 1 2))=0 := by
    have h := hs (rankTwoRef+s•T) (N.add_mem href (N.smul_mem s hT))
    have hd := hs T hT
    simp [Matrix.det_fin_three,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,rankTwoRef] at h hd
    linear_combination h - s^3*hd
  let d := T 2 2
  let e := T 2 2*(T 0 0+T 1 1)-(T 2 0*T 0 2+T 2 1*T 1 2)
  have h1 : d+e=0 := by simpa [d,e] using he 1
  have h2 : r*d+r^2*e=0 := he r
  have hz : r*(r-1)*e=0 := by linear_combination h2-r*h1
  have hze := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hr0 (sub_ne_zero.mpr hr1))
  have hd : d=0 := by rwa [hze,add_zero] at h1
  change T 2 2=0 at hd
  change T 2 2*(T 0 0+T 1 1)-(T 2 0*T 0 2+T 2 1*T 1 2)=0 at hze
  rw [hd,zero_mul,zero_sub,neg_eq_zero] at hze
  exact ⟨hd,hze⟩

theorem rankTwoRef_binary (Q : Fin 3→Mat3 K) (hq : EntrySymmetrizer Q rankTwoRef) :
    (∀ v:Fin 3,Q 0 2 v=0) ∧ (∀ v:Fin 3,Q 1 2 v=0) := by
  constructor
  · intro v
    have hh := hq 0 v 2
    simpa [rankTwoRef,Fin.sum_univ_three] using hh.symm
  · intro v
    have hh := hq 1 v 2
    simpa [rankTwoRef,Fin.sum_univ_three] using hh.symm

theorem binary_net_column_identity (Q : Fin 3→Mat3 K)
    (h0 : ∀ v:Fin 3,Q 0 2 v=0) (h1 : ∀ v:Fin 3,Q 1 2 v=0)
    (T : Mat3 K) (hsym : EntrySymmetrizer Q T) (hd : T 2 2=0) :
    ∀ u v : Fin 3, T 0 2*Q 0 u v+T 1 2*Q 1 u v=T 2 u*Q 2 2 v := by
  intro u v
  have he := hsym u v 2
  simp [Fin.sum_univ_three,h0,h1,hd,mul_comm] at he
  simpa [mul_comm] using he

theorem aligned_from_rankTwo_reference (N : Submodule K (Mat3 K)) (Q : Fin 3→Mat3 K)
    (href : rankTwoRef∈N) (hsing : ∀ T∈N,T.det=0)
    (hs : ∀ T∈N,EntrySymmetrizer Q T)
    (hQsym : ∀ a u v,Q a u v=Q a v u)
    (hQind : ∀ a b : K,(∀ u v,a*Q 0 u v+b*Q 1 u v=0)→a=0∧b=0)
    (hQrad : ∃ a v,Q a 2 v≠0)
    (hcol : ∃ T∈N,T 0 2≠0∨T 1 2≠0∨T 2 2≠0) :
    ∃ b0 b1 l0 l1 : K,(b0≠0∨b1≠0) ∧ (l0≠0∨l1≠0) ∧
      l0*b0+l1*b1=0 ∧ (∀ T∈N,∃ c,aligned b0 b1 l0 l1 T c) ∧
      (∃ T∈N,∃ c≠(0:K),aligned b0 b1 l0 l1 T c) := by
  obtain ⟨h0,h1⟩ := rankTwoRef_binary Q (hs rankTwoRef href)
  have hcoef (T : Mat3 K) (hT : T∈N) := singular_rankTwoRef_coeffs N href hsing T hT
  have hcolid (T : Mat3 K) (hT : T∈N) := binary_net_column_identity Q h0 h1 T (hs T hT) (hcoef T hT).1
  have hrow : ∃ T∈N,T 2 0≠0∨T 2 1≠0 := by
    by_contra! hbad
    obtain ⟨X,hX,hx⟩ := hcol
    obtain ⟨hx0,hx1⟩ := hbad X hX
    have hX2 := (hcoef X hX).1
    have hrel : ∀ u v : Fin 3,X 0 2*Q 0 u v+X 1 2*Q 1 u v=0 := by
      intro u v
      have he := hcolid X hX u v
      fin_cases u
      · simpa [hx0] using he
      · simpa [hx1] using he
      · simpa [hX2] using he
    obtain ⟨ha,hb⟩ := hQind _ _ hrel
    rcases hx with hh|hh|hh <;> contradiction
  obtain ⟨X,hX,hXrow⟩ := hrow
  have hQ22 : Q 2 2 2=0 := by
    have hx (u : Fin 3) : X 2 u*Q 2 2 2=0 := by
      have he := (hcolid X hX u 2).symm
      simpa [hQsym 0 u 2,hQsym 1 u 2,h0,h1] using he
    rcases hXrow with h|h
    · exact (mul_eq_zero.mp (hx 0)).resolve_left h
    · exact (mul_eq_zero.mp (hx 1)).resolve_left h
  let l0 := Q 2 2 0
  let l1 := Q 2 2 1
  have hl : l0≠0∨l1≠0 := by
    by_contra! hn
    obtain ⟨a,v,ha⟩ := hQrad
    apply ha
    fin_cases a
    · exact h0 v
    · exact h1 v
    · fin_cases v
      · exact hn.1
      · exact hn.2
      · exact hQ22
  have hprop (T : Mat3 K) (hT : T∈N) : ∃ c : K,T 2 0=c*l0 ∧ T 2 1=c*l1 := by
    have h01 := hcolid T hT 0 1
    have h10 := hcolid T hT 1 0
    rw [hQsym 0 1 0,hQsym 1 1 0] at h10
    have hr : T 2 0*l1=T 2 1*l0 := h01.symm.trans h10
    by_cases h0 : l0=0
    · have h1 := hl.resolve_left (by simpa using h0)
      have ht0 : T 2 0=0 := by simpa [h0,mul_eq_zero,h1] using hr
      refine ⟨T 2 1/l1,by simp [ht0,h0],?_⟩
      field_simp [h1]
    · refine ⟨T 2 0/l0,?_ ,?_⟩
      · field_simp [h0]
      · field_simp [h0]
        linear_combination -hr
  obtain ⟨cX,hX0,hX1⟩ := hprop X hX
  have hcX : cX≠0 := by
    intro hz
    rcases hXrow with h|h
    · apply h; simp [hX0,hz]
    · apply h; simp [hX1,hz]
  let Y := cX⁻¹•X
  have hY : Y∈N := N.smul_mem _ hX
  have hY0 : Y 2 0=l0 := by simp [Y,Matrix.smul_apply,smul_eq_mul,hX0,← mul_assoc,inv_mul_cancel₀ hcX]
  have hY1 : Y 2 1=l1 := by simp [Y,Matrix.smul_apply,smul_eq_mul,hX1,← mul_assoc,inv_mul_cancel₀ hcX]
  let b0 := Y 0 2
  let b1 := Y 1 2
  have hYb0 : Y 0 2=b0 := rfl
  have hYb1 : Y 1 2=b1 := rfl
  have hq0 : Q 2 2 0=l0 := rfl
  have hq1 : Q 2 2 1=l1 := rfl
  have hb : b0≠0∨b1≠0 := by
    by_contra! he
    rcases hl with h|h
    · have hq := hcolid Y hY 0 0
      rw [hYb0,hYb1,he.1,he.2,hY0,hq0] at hq
      simp at hq
      exact h hq
    · have hq := hcolid Y hY 1 1
      rw [hYb0,hYb1,he.1,he.2,hY1,hq1] at hq
      simp at hq
      exact h hq
  have hbl : l0*b0+l1*b1=0 := by simpa [b0,b1,hY0,hY1] using (hcoef Y hY).2
  refine ⟨b0,b1,l0,l1,hb,hl,hbl,?_,Y,hY,1,one_ne_zero,?_⟩
  · intro T hT
    obtain ⟨c,hc0,hc1⟩ := hprop T hT
    have hrowc (u : Fin 3) : T 2 u=c*Y 2 u := by
      fin_cases u
      · change T 2 0=c*Y 2 0
        rw [hc0,hY0]
      · change T 2 1=c*Y 2 1
        rw [hc1,hY1]
      · change T 2 2=c*Y 2 2
        rw [(hcoef T hT).1,(hcoef Y hY).1,mul_zero]
    have hrel : ∀ u v : Fin 3,(T 0 2-c*b0)*Q 0 u v+(T 1 2-c*b1)*Q 1 u v=0 := by
      intro u v
      have hT' := hcolid T hT u v
      rw [hrowc] at hT'
      have hY' := hcolid Y hY u v
      change b0*Q 0 u v+b1*Q 1 u v=Y 2 u*Q 2 2 v at hY'
      linear_combination hT'-c*hY'
    obtain ⟨hA,hB⟩ := hQind _ _ hrel
    exact ⟨c,sub_eq_zero.mp hA,sub_eq_zero.mp hB,hc0,hc1,(hcoef T hT).1⟩
  · simp [aligned,b0,b1,hY0,hY1,(hcoef Y hY).1]

theorem singular_rankTwo_reference_block_rank_le_four (N : Submodule K (Mat3 K)) (Q : Fin 3→Mat3 K)
    (href : rankTwoRef∈N) (hsing : ∀ T∈N,T.det=0)
    (hs : ∀ T∈N,EntrySymmetrizer Q T)
    (hQsym : ∀ a u v,Q a u v=Q a v u)
    (hQind : ∀ a b : K,(∀ u v,a*Q 0 u v+b*Q 1 u v=0)→a=0∧b=0)
    (hQrad : ∃ a v,Q a 2 v≠0)
    (hcol : ∃ T∈N,T 0 2≠0∨T 1 2≠0∨T 2 2≠0)
    (A B C D : Mat3 K) (hA : A∈N) (hB : B∈N) (hC : C∈N) (hD : D∈N) :
    Module.finrank K (mixedPairBlock A.mulVecLin B.mulVecLin C.mulVecLin D.mulVecLin).range≤4 := by
  obtain ⟨b0,b1,l0,l1,hb,hl,hbl,halign,hnonzero⟩ :=
    aligned_from_rankTwo_reference N Q href hsing hs hQsym hQind hQrad hcol
  exact singular_aligned_net_block_rank_le_four N b0 b1 l0 l1 hb hl hbl hsing halign hnonzero A B C D hA hB hC hD

#print axioms singular_rankTwoRef_coeffs
#print axioms aligned_from_rankTwo_reference
#print axioms singular_rankTwo_reference_block_rank_le_four
end M3Foundation
