import NativeCoordinateExchange
import RankOnePairGeometry
/-! All literal dual bases having rank-one tests forces a single
orientation (row or column) at every co-support vertex. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I:Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]
variable {T:MatrixTape K P Q S I} {G:Finset I}
variable {E:Submodule K (Matrix P S K)} {d:ℕ}

def LiteralAdj (b:LiteralTestBasis T G E d) (i j:Fin d) : Prop :=
  ∃ l∈G,T.gamma (b.test i).val l≠0 ∧ T.gamma (b.test j).val l≠0

theorem literalAdj_symm (b:LiteralTestBasis T G E d) {i j:Fin d}
    (h:LiteralAdj b i j) : LiteralAdj b j i := by
  obtain ⟨l,hl,hi,hj⟩:=h
  exact ⟨l,hl,hj,hi⟩

variable (b:LiteralTestBasis T G E d)
variable (hAll : ∀ B:LiteralTestBasis T G E d,∀ i,(B.test i).val.rank≤1)
variable (a:Fin d→P→K) (r:Fin d→S→K) (ha:∀ i,a i≠0) (hr:∀ i,r i≠0)
variable (hOuter:∀ i,(b.test i).val=Matrix.vecMulVec (a i) (r i))

include hAll ha hr hOuter in
theorem literalAdj_common_line (i j:Fin d) (hij:i≠j) (h:LiteralAdj b i j) :
    K∙a i=K∙a j ∨ K∙r i=K∙r j := by
  classical
  obtain ⟨l,hl,hi,hj⟩:=h
  let c:=T.gamma (b.test i).val l/T.gamma (b.test j).val l
  have hc : c≠0:=div_ne_zero hi hj
  have hh:=hAll (b.exchange j l hj hl) i
  rw [b.exchange_test] at hh
  simp only [LiteralTestBasis.exchangeVector,if_neg hij,Submodule.coe_sub,Submodule.coe_smul] at hh
  change ((b.test i).val-c • (b.test j).val).rank≤1 at hh
  rw [hOuter i,hOuter j] at hh
  exact common_line_of_outer_sub_rank_le_one _ _ _ _ (ha i) (ha j) (hr i) (hr j) c hc hh

include ha hr hOuter in
theorem literal_tests_not_both_lines (i j:Fin d) (hij:i≠j)
    (hc:K∙a i=K∙a j) (hs:K∙r i=K∙r j) : False := by
  obtain ⟨c,hc0,hc'⟩:=scalar_of_equal_line (ha j) hc
  obtain ⟨e,he0,he'⟩:=scalar_of_equal_line (hr j) hs
  have hh : (b.test j).val=(c*e) • (b.test i).val := by
    rw [hOuter i,hOuter j,hc',he']
    ext p q
    simp [Matrix.vecMulVec_apply]
    ring
  -- The exact selected coefficient at label j distinguishes the two.
  have he':=congrArg (fun M=>T.gamma M (b.label j)) hh
  change T.gamma (b.test j).val (b.label j)=T.gamma ((c*e) • (b.test i).val) (b.label j) at he'
  have hg : T.gamma ((c*e) • (b.test i).val) (b.label j)=(c*e)*T.gamma (b.test i).val (b.label j) := by
    rw [← MatrixTape.gammaLin_apply,map_smul,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply]
  rw [hg,b.eval j j,if_pos rfl,b.eval i j,if_neg hij,mul_zero] at he'
  exact one_ne_zero he'

include hAll ha hr hOuter in
theorem literalAdj_no_mixed_row_col (i j k:Fin d) (hij:i≠j) (hjk:j≠k)
    (h1:LiteralAdj b i j) (h2:LiteralAdj b j k)
    (hrow:K∙r i=K∙r j) (hcol:K∙a j=K∙a k) : False := by
  classical
  have haij : K∙a i≠K∙a j := fun he=>literal_tests_not_both_lines b a r ha hr hOuter i j hij he hrow
  have hrjk : K∙r j≠K∙r k := fun he=>literal_tests_not_both_lines b a r ha hr hOuter j k hjk hcol he
  have haik : K∙a i≠K∙a k := by rwa [← hcol]
  have hrik : K∙r i≠K∙r k := by rwa [hrow]
  have hik : i≠k := fun he=>haik (by rw [he])
  have hno : ¬LiteralAdj b i k := fun he=>
    (literalAdj_common_line b hAll a r ha hr hOuter i k hik he).elim haik hrik
  obtain ⟨l,hl,hil,hjl⟩:=h1
  obtain ⟨m,hm,hjm,hkm⟩:=h2
  have hkl : T.gamma (b.test k).val l=0 := by
    by_contra he
    exact hno ⟨l,hl,hil,he⟩
  have him : T.gamma (b.test i).val m=0 := by
    by_contra he
    exact hno ⟨m,hm,he,hkm⟩
  let c:=T.gamma (b.test i).val l/T.gamma (b.test j).val l
  have hc:c≠0:=div_ne_zero hil hjl
  let b1:=b.exchange j l hjl hl
  have hb1i : (b1.test i).val=(b.test i).val-c • (b.test j).val := by
    rw [show b1.test i=b.exchangeVector j l i from b.exchange_test j l hjl hl i]
    simp [LiteralTestBasis.exchangeVector,hij,c]
  have hb1k : b1.test k=b.test k := by
    rw [show b1.test k=b.exchangeVector j l k from b.exchange_test j l hjl hl k]
    simp [LiteralTestBasis.exchangeVector,Ne.symm hjk,hkl]
  have hb1im : T.gamma (b1.test i).val m≠0 := by
    rw [show b1.test i=b.exchangeVector j l i from b.exchange_test j l hjl hl i,
      b.exchangeVector_gamma_of_ne j l m i hij,him,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hc hjm)
  have hb1km : T.gamma (b1.test k).val m≠0 := by rw [hb1k]; exact hkm
  let e:=T.gamma (b1.test i).val m/T.gamma (b1.test k).val m
  have he:e≠0:=div_ne_zero hb1im hb1km
  let b2:=b1.exchange k m hb1km hm
  have hR:=hAll b2 i
  have hb2 : (b2.test i).val=(b.test i).val-c • (b.test j).val-e • (b.test k).val := by
    rw [show b2.test i=b1.exchangeVector k m i from b1.exchange_test k m hb1km hm i]
    simp only [LiteralTestBasis.exchangeVector,if_neg hik,Submodule.coe_sub,Submodule.coe_smul]
    change (b1.test i).val-e • (b1.test k).val=_
    rw [hb1i,hb1k]
  rw [hb2] at hR
  obtain ⟨rho,hrho,hrj⟩:=scalar_of_equal_line (hr j) hrow
  obtain ⟨sigma,hsigma,hak⟩:=scalar_of_equal_line (ha k) hcol
  have hMat : (b.test i).val-c • (b.test j).val-e • (b.test k).val=
      Matrix.vecMulVec (a i) (r i)+(-c*rho) • Matrix.vecMulVec (a j) (r i)+
        (-e*sigma) • Matrix.vecMulVec (a j) (r k) := by
    rw [hOuter i,hOuter j,hOuter k,hrj,hak]
    ext p q
    simp [Matrix.vecMulVec_apply]
    ring
  have h2rank:=outer_mixed_three_rank_ge_two (a i) (a j) (r i) (r k) (-c*rho) (-e*sigma)
    (mul_ne_zero (neg_ne_zero.mpr he) hsigma)
    (independent_of_distinct_lines (ha i) (ha j) haij)
    (independent_of_distinct_lines (hr i) (hr k) hrik)
  rw [hMat] at hR
  omega

#print axioms literalAdj_common_line
#print axioms literalAdj_no_mixed_row_col
end M3Native
