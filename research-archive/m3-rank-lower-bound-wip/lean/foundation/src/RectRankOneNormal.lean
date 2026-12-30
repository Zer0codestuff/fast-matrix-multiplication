import RectNormal
/-! Rank-one-normal rectangular hyperplane: delete literal U pivots
outside the full two-by-two native subbank. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

/-- The partial native identities suffice for the exact restricted tape;
the ambient literal triple need not itself be an exact full tape. -/
theorem doubleRestricted_exact_partial (T : MatrixTape K P Q S I)
    (G : Finset I) (a ap : Fin 2 → P → K) (r x : Fin 2 → S → K)
    (ha : ∀ p p',dotProduct (ap p) (a p')=if p=p' then 1 else 0)
    (hr : ∀ s s',dotProduct (r s') (x s)=if s=s' then 1 else 0)
    (hmul : ∀ p s (B : Matrix S Q K),
      (∑ i∈G,(T.beta B i*T.gamma (Matrix.vecMulVec (a p) (r s)) i) • T.U i)
        = Matrix.vecMulVec (a p) (r s)*B) :
    (doubleRestrictedTape T G a ap r x).BrentExact := by
  classical
  intro p q q' s s' p'
  let C := Matrix.vecMulVec (a p') (r s')
  let B := Matrix.vecMulVec (x s) (Pi.single q' (1 : K))
  have he := hmul p' s' B
  have hproj := congrArg (rowApply (ap p)) he
  rw [map_sum] at hproj
  simp_rw [map_smul] at hproj
  have hb : rowApply (ap p) (C*B) =
      (if s=s' then 1 else 0) • ((if p=p' then 1 else 0) •
        (Pi.single q' (1 : K) : Q → K)) := by
    simp only [C,B,Matrix.vecMulVec_mul_vecMulVec,rowApply_outer,ha,hr]
    by_cases h1 : p=p' <;> by_cases h2 : s=s' <;> simp [h1,h2]
  change rowApply (ap p) (C*B)=_ at hb
  change _=rowApply (ap p) (C*B) at hproj
  rw [hb] at hproj
  have hq := congrFun hproj q
  change (∑ i : G, (doubleRestrictedTape T G a ap r x).U i p q *
    (doubleRestrictedTape T G a ap r x).V i q' s *
    (doubleRestrictedTape T G a ap r x).W i s' p') = _
  simp only [doubleRestrictedTape]
  rw [← (Finset.sum_subtype G (fun _ => Iff.rfl) (fun i : I =>
    rowApply (ap p) (T.U i) q * (T.V i).mulVec (x s) q' *
      T.gamma (Matrix.vecMulVec (a p') (r s')) i))]
  have hq' : (∑ i∈G,(T.beta B i*T.gamma C i) * rowApply (ap p) (T.U i) q) =
      (if s=s' then 1 else 0)*(if p=p' then 1 else 0)*(if q=q' then 1 else 0) := by
    by_cases hpp : p=p' <;> by_cases hqq : q=q' <;> by_cases hss : s=s' <;>
      simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_assoc,hpp,hqq,hss] using hq
  calc
    _ = ∑ i∈G,(T.beta B i*T.gamma C i) * rowApply (ap p) (T.U i) q := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show T.beta B i = (T.V i).mulVec (x s) q' from beta_outer_single T (x s) q' i]
      ring
    _ = _ := by
      rw [hq']
      by_cases hpp : p=p' <;> by_cases hqq : q=q' <;> by_cases hss : s=s' <;> simp [hpp,hqq,hss]

/-- Rank-one normal normalized: a full two-by-two physical subbank on
two independent column directions is supported, as is an extra rank-one
test outside that physical column plane. -/
theorem rect_hyperplane14_rank1_normalized [Nonempty Q]
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hq : Fintype.card Q=3)
    (G : Finset I)
    (a ap : Fin 2→P→K) (r x : Fin 2→S→K)
    (k b : P→K) (s z : S→K)
    (ha : ∀ p p',dotProduct (ap p) (a p')=if p=p' then 1 else 0)
    (hr : ∀ s s',dotProduct (r s') (x s)=if s=s' then 1 else 0)
    (hk : ∀ p,dotProduct k (a p)=0)
    (hb : dotProduct k b=1) (hs : dotProduct s z=1)
    (hG : ∀ p s i,i∉G→T.gamma (Matrix.vecMulVec (a p) (r s)) i=0)
    (hbG : ∀ i∉G,T.gamma (Matrix.vecMulVec b s) i=0) :
    14≤G.card := by
  classical
  obtain ⟨J,hJ,hli,hJc⟩ := finset_span_basis (K := K) G (fun i => rowApply k (T.U i))
  rw [row_pivot_span h G b k s z hb hs hbG,finrank_top,Module.finrank_fintype_fun_eq_card,hq] at hJc
  obtain ⟨g,hg⟩ := M3Foundation.linear_interpolate (Y := Matrix P Q K) hli
    (fun i : {i // i∈J} => T.U i)
  let T' : MatrixTape K P Q S I := ⟨fun i => T.U i-g (rowApply k (T.U i)),T.V,T.W⟩
  let R := G \ J
  have hmul (p s : Fin 2) (B : Matrix S Q K) :
      (∑ i∈R,(T'.beta B i*T'.gamma (Matrix.vecMulVec (a p) (r s)) i) • T'.U i)
        = Matrix.vecMulVec (a p) (r s)*B := by
    let C := Matrix.vecMulVec (a p) (r s)
    have he := native_mul_sum_support h C B G (fun i hi => hG p s i hi)
    have hproj := congrArg (rowApply k) he
    rw [map_sum] at hproj
    simp_rw [map_smul] at hproj
    have hz : rowApply k (C*B)=0 := by
      change rowApply k (Matrix.vecMulVec (a p) (r s)*B)=0
      rw [Matrix.vecMulVec_mul,rowApply_outer,hk,zero_smul]
    rw [hz] at hproj
    have hcorr : (∑ i∈G,(T.beta B i*T.gamma C i) • T'.U i)=C*B := by
      change (∑ i∈G,(T.beta B i*T.gamma C i) • (T.U i-g (rowApply k (T.U i))))=_
      simp_rw [smul_sub,Finset.sum_sub_distrib]
      rw [he]
      -- The weighted projected sum is zero.
      have hg0 : (∑ i∈G,(T.beta B i*T.gamma C i) • g (rowApply k (T.U i)))=0 := by
        simp_rw [← map_smul]
        rw [← map_sum,← map_sum,he,hz,map_zero]
      rw [hg0,sub_zero]
    change (∑ i∈R,(T.beta B i*T.gamma C i) • T'.U i)=C*B
    rw [← hcorr]
    apply Finset.sum_subset (Finset.sdiff_subset)
    intro i hi hnot
    have hiJ : i∈J := by
      by_contra hJ0
      exact hnot (Finset.mem_sdiff.mpr ⟨hi,hJ0⟩)
    have hzero : T'.U i=0 := sub_eq_zero.mpr (hg ⟨i,hiJ⟩).symm
    simp [hzero]
  have hT := doubleRestricted_exact_partial T' R a ap r x ha hr hmul
  have hh := hT.reverse.rect223_allFields (by simp) (by simp) hq
  rw [Fintype.card_coe] at hh
  have hR : R.card=G.card-J.card := by rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hJ]
  omega

#print axioms doubleRestricted_exact_partial
#print axioms rect_hyperplane14_rank1_normalized
end M3Native
