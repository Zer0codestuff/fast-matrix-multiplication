import NativeCoordinateCuts
/-! Change a literal dual basis by replacing one active coefficient.
The new physical test columns are the exact elementary pivot updates. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]

noncomputable def LiteralTestBasis.exchangeLabel
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i:I) (hi:T.gamma (b.test k).val i≠0) : Fin d↪I := by
  refine ⟨fun j=>if j=k then i else b.label j,?_⟩
  intro x y he
  by_cases hx:x=k <;> by_cases hy:y=k
  · exact hx.trans hy.symm
  · subst x
    simp [hy] at he
    have hz:=b.eval k y
    rw [← he,if_neg (Ne.symm hy)] at hz
    exact False.elim (hi hz)
  · subst y
    simp [hx] at he
    have hz:=b.eval k x
    rw [he,if_neg (Ne.symm hx)] at hz
    exact False.elim (hi hz)
  · simp [hx,hy] at he
    exact he

theorem LiteralTestBasis.exchangeLabel_apply
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i:I) (hi:T.gamma (b.test k).val i≠0)
    (j:Fin d) : b.exchangeLabel k i hi j=if j=k then i else b.label j := rfl

noncomputable def LiteralTestBasis.exchangeVector
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i:I) : Fin d→E :=
  fun j=>if j=k then (T.gamma (b.test k).val i)⁻¹ • b.test k else
    b.test j-(T.gamma (b.test j).val i/T.gamma (b.test k).val i) • b.test k

theorem LiteralTestBasis.exchange_eval
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i:I) (hi:T.gamma (b.test k).val i≠0)
    (j l:Fin d) :
    T.gamma (b.exchangeVector k i j).val (b.exchangeLabel k i hi l)=if j=l then 1 else 0 := by
  rw [b.exchangeLabel_apply k i hi l]
  by_cases hj:j=k <;> by_cases hl:l=k
  · subst j; subst l
    rw [if_pos rfl,if_pos rfl]
    simp only [LiteralTestBasis.exchangeVector,if_pos rfl]
    change coeffForm T E i ((T.gamma (b.test k).val i)⁻¹ • b.test k)=1
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hi
  · subst j
    rw [if_neg hl,if_neg (Ne.symm hl)]
    simp only [LiteralTestBasis.exchangeVector,if_pos rfl]
    change coeffForm T E (b.label l) ((T.gamma (b.test k).val i)⁻¹ • b.test k)=0
    rw [map_smul,smul_eq_mul]
    change (T.gamma (b.test k).val i)⁻¹*T.gamma (b.test k).val (b.label l)=0
    rw [b.eval,if_neg (Ne.symm hl),mul_zero]
  · subst l
    rw [if_pos rfl,if_neg hj]
    simp only [LiteralTestBasis.exchangeVector,if_neg hj]
    change coeffForm T E i (b.test j-(T.gamma (b.test j).val i/T.gamma (b.test k).val i) • b.test k)=0
    rw [map_sub,map_smul,smul_eq_mul]
    change T.gamma (b.test j).val i-(T.gamma (b.test j).val i/T.gamma (b.test k).val i)*T.gamma (b.test k).val i=0
    rw [div_mul_cancel₀ _ hi,sub_self]
  · rw [if_neg hl]
    simp only [LiteralTestBasis.exchangeVector,if_neg hj]
    change coeffForm T E (b.label l) (b.test j-(T.gamma (b.test j).val i/T.gamma (b.test k).val i) • b.test k)=_
    rw [map_sub,map_smul,smul_eq_mul]
    change T.gamma (b.test j).val (b.label l)-
      (T.gamma (b.test j).val i/T.gamma (b.test k).val i)*T.gamma (b.test k).val (b.label l)=_
    rw [b.eval j l,b.eval k l,if_neg (Ne.symm hl),mul_zero,sub_zero]

theorem LiteralTestBasis.exchangeVector_gamma_of_ne
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i l:I) (j:Fin d) (hj:j≠k) :
    T.gamma (b.exchangeVector k i j).val l=
      T.gamma (b.test j).val l-
        (T.gamma (b.test j).val i/T.gamma (b.test k).val i)*T.gamma (b.test k).val l := by
  simp only [LiteralTestBasis.exchangeVector,if_neg hj]
  change coeffForm T E l (b.test j-(T.gamma (b.test j).val i/T.gamma (b.test k).val i) • b.test k)=_
  rw [map_sub,map_smul,smul_eq_mul]
  rfl

noncomputable def LiteralTestBasis.exchange
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i:I) (hi:T.gamma (b.test k).val i≠0) (hG:i∈G) :
    LiteralTestBasis T G E d := by
  classical
  let v:=b.exchangeVector k i
  have hli : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have he:=congrArg (coeffForm T E (b.exchangeLabel k i hi j)) hg
    rw [map_sum,map_zero] at he
    simp_rw [map_smul,smul_eq_mul] at he
    change (∑ l,g l*T.gamma (v l).val (b.exchangeLabel k i hi j))=0 at he
    have hev (l:Fin d) : T.gamma (v l).val (b.exchangeLabel k i hi j)=if l=j then 1 else 0 :=
      b.exchange_eval k i hi l j
    simp_rw [hev] at he
    simpa [mul_ite] using he
  have hspan : Submodule.span K (Set.range v)=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli]
    exact (Module.finrank_eq_card_basis b.test).symm
  let B:=Module.Basis.mk hli (by rw [hspan])
  refine ⟨b.exchangeLabel k i hi,?_,B,?_⟩
  · intro j
    by_cases hj:j=k
    · simpa [b.exchangeLabel_apply,hj] using hG
    · simpa [b.exchangeLabel_apply,hj] using b.in_support j
  · intro j l
    simpa [B,v] using b.exchange_eval k i hi j l

theorem LiteralTestBasis.exchange_test
    {T:MatrixTape K P Q S I} {G:Finset I} {E:Submodule K (Matrix P S K)} {d:ℕ}
    (b:LiteralTestBasis T G E d) (k:Fin d) (i:I) (hi:T.gamma (b.test k).val i≠0) (hG:i∈G) (j:Fin d) :
    (b.exchange k i hi hG).test j=b.exchangeVector k i j := by
  simp [LiteralTestBasis.exchange]

#print axioms LiteralTestBasis.exchange
#print axioms LiteralTestBasis.exchange_test
end M3Native
