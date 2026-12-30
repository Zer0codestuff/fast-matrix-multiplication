import PartialNativeBounds
/-! Partial native full 2-by-2 bank rank and projection budget. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
theorem doubleRestricted_exact_partial_literal {T : MatrixTape K P Q S I} (G : Finset I) (a ap : Fin 2 → P → K) (r x : Fin 2 → S → K)
    (ha : ∀ p p',dotProduct (ap p) (a p')=if p=p' then 1 else 0)
    (hr : ∀ s s',dotProduct (r s') (x s)=if s=s' then 1 else 0)
    (h : ∀ p s,nativeCBExact T (Matrix.vecMulVec (a p) (r s)))
    (hz : ∀ p s i, i∉G → T.gamma (Matrix.vecMulVec (a p) (r s)) i=0) :
    (doubleRestrictedTape T G a ap r x).BrentExact := by
  classical
  intro p q q' s s' p'
  let C := Matrix.vecMulVec (a p') (r s')
  let B := Matrix.vecMulVec (x s) (Pi.single q' (1 : K))
  have he := native_mul_sum_support_partial C (h p' s') B G (fun i hi => hz p' s' i hi)
  have hproj := congrArg (rowApply (ap p)) he
  rw [map_sum] at hproj
  simp_rw [map_smul] at hproj
  have hb : rowApply (ap p) (C*B) =
      (if s=s' then 1 else 0) • ((if p=p' then 1 else 0) •
        (Pi.single q' (1 : K) : Q → K)) := by
    simp only [C,B,Matrix.vecMulVec_mul_vecMulVec,rowApply_outer,ha,hr]
    by_cases h1 : p=p' <;> by_cases h2 : s=s' <;> simp [h1,h2]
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

theorem full_doubleBank_support_partial [Nonempty Q]
    {T : MatrixTape K P Q S I} (hq : Fintype.card Q=3)
    (G : Finset I) (H : Submodule K (P → K)) (R : Submodule K (S → K))
    (hH : Module.finrank K H=2) (hR : Module.finrank K R=2)
    (h : nativeThirdExact T (doubleBank H R))
    (hE : supported T G (doubleBank H R)) : 11≤G.card := by
  have hHn : H≠⊥ := by intro he; rw [he,finrank_bot] at hH; omega
  have hRn : R≠⊥ := by intro he; rw [he,finrank_bot] at hR; omega
  obtain ⟨b,hb,hb0⟩ := (Submodule.ne_bot_iff _).mp hHn
  obtain ⟨t,ht,ht0⟩ := (Submodule.ne_bot_iff _).mp hRn
  obtain ⟨a,ha,hli,_⟩ := pair_basis_of_nonzero H hH b hb hb0
  obtain ⟨s,hs,hlis,_⟩ := pair_basis_of_nonzero R hR t ht ht0
  obtain ⟨ap,bp,h1,h2,h3,h4⟩ := dual_pair a b hli
  obtain ⟨x,y,h5,h6,h7,h8⟩ := dual_pair s t hlis
  let A : Fin 2 → P → K := ![a,b]
  let Ap : Fin 2 → P → K := ![ap,bp]
  let Rr : Fin 2 → S → K := ![s,t]
  let X : Fin 2 → S → K := ![x,y]
  have ha' : ∀ p p',dotProduct (Ap p) (A p')=if p=p' then 1 else 0 := by
    simp [Fin.forall_fin_two,A,Ap,h1,h2,h3,h4]
  have hr' : ∀ s s',dotProduct (Rr s') (X s)=if s=s' then 1 else 0 := by
    intro i j
    rw [dotProduct_comm]
    have hh : ∀ i j : Fin 2,dotProduct (X i) (Rr j)=if i=j then 1 else 0 := by
      simp [Fin.forall_fin_two,Rr,X,h5,h6,h7,h8]
    exact hh i j
  have hmem : ∀ p s,Matrix.vecMulVec (A p) (Rr s)∈doubleBank H R := by
    intro p s
    apply outer_mem_doubleBank
    · have hh : ∀ p,A p∈H := by simp [Fin.forall_fin_two,A,ha,hb]
      exact hh p
    · have hh : ∀ s,Rr s∈R := by simp [Fin.forall_fin_two,Rr,hs,ht]
      exact hh s
  have hz : ∀ p s i,i∉G→T.gamma (Matrix.vecMulVec (A p) (Rr s)) i=0 := by
    intro p s i hi
    apply hE _ _ i hi
    apply outer_mem_doubleBank
    · have hh : ∀ p,A p∈H := by simp [Fin.forall_fin_two,A,ha,hb]
      exact hh p
    · have hh : ∀ s,Rr s∈R := by simp [Fin.forall_fin_two,Rr,hs,ht]
      exact hh s
  have hT := doubleRestricted_exact_partial_literal G A Ap Rr X ha' hr' (fun p s=>h _ (hmem p s)) hz
  have hl := hT.reverse.rect223_allFields (by simp) (by simp) hq
  rwa [Fintype.card_coe] at hl


theorem full_doubleBank_projected_U_budget [Nonempty Q]
    {T : MatrixTape K P Q S I} (hq : Fintype.card Q=3)
    (G : Finset I) (H : Submodule K (P→K)) (R : Submodule K (S→K))
    (hH : Module.finrank K H=2) (hR : Module.finrank K R=2)
    (h : nativeThirdExact T (doubleBank H R))
    (hE : supported T G (doubleBank H R)) :
    11+Module.finrank K (activeU T G)≤G.card+6 := by
  classical
  let L := columnBank (Q:=Q) H
  obtain ⟨J,hJ,hli,hd⟩ := projected_U_rank_budget T G L
  have htarget (C : Matrix P S K) (hC : C∈doubleBank H R) (B : Matrix S Q K) :
      C*B∈L := by
    intro q
    have he : (fun p=>(C*B) p q)=∑ s,B s q • (fun p=>C p s) := by
      funext p
      simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
    rw [he]
    exact Submodule.sum_mem _ (fun s _=>Submodule.smul_mem _ _ (hC.1 s))
  obtain ⟨T',hT',hE',_⟩ := native_graph_delete_U G _ h hE L htarget J hJ hli
  have hN := full_doubleBank_support_partial hq (G\J) H R hH hR hT' hE'
  rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hJ] at hN
  change Module.finrank K (activeU T G)≤Module.finrank K L+J.card at hd
  rw [columnBank_finrank,hq,hH] at hd
  have hj := Finset.card_le_card hJ
  omega

#print axioms full_doubleBank_support_partial
#print axioms full_doubleBank_projected_U_budget
end M3Native
