import OneMissSeven

/-! Isolated exterior selector: literal physical pointbank separation
and an exact scalar native test, with no projected-rank lower premise. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I
local notation "M" => Matrix (Fin 3) (Fin 3) K

theorem point_scalar_zero
    (a ell z:Fin 3→K) (V:M) (hV:V∈pointBank a)
    (he:dotProduct ell a=0) : dotProduct ell (V.mulVec z)=0 := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (point_column_mulVec_mem a z V hV)
  rw [←hc,dotProduct_smul,he,smul_zero]

theorem eval_outer_scalar (ell z a b:Fin 3→K) :
    dotProduct ell ((Matrix.vecMulVec a b).mulVec z)=
      dotProduct b z*dotProduct ell a := by
  have hh:(Matrix.vecMulVec a b).mulVec z=dotProduct b z • a:=by
    funext j
    change (∑ i,a j*b i*z i)=(∑ i,b i*z i)*a j
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hh,dotProduct_smul] <;> rfl

theorem native_selector_scalar_zero
    {T:Tape} (h:T.BrentExact)
    (q p a s ell z:Fin 3→K) (he:dotProduct ell q=0) :
    ∑ i,T.gamma (Matrix.vecMulVec a s) i *
      T.alpha (Matrix.vecMulVec q p) i * dotProduct ell ((T.V i).mulVec z)=0 := by
  classical
  let f : M→ₗ[K] K:=(dotLin ell).comp (rightApply z)
  have heq:=congrArg (fun V:M=>f V) (h.mul_cycleAC (Matrix.vecMulVec q p) (Matrix.vecMulVec a s))
  rw [map_sum] at heq
  simp only [map_smul,smul_eq_mul] at heq
  have hh:f (Matrix.vecMulVec q p*Matrix.vecMulVec a s)=0:=by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    change dotProduct ell ((Matrix.vecMulVec q (dotProduct p a • s)).mulVec z)=0
    rw [eval_outer_scalar,he,mul_zero]
  rw [hh] at heq
  exact heq

theorem outer_in_pointBank (a b:Fin 3→K):Matrix.vecMulVec a b∈pointBank a:=by
  intro j
  exact Submodule.mem_span_singleton.mpr ⟨b j,by funext i;simp [Matrix.vecMulVec_apply,mul_comm]⟩

theorem outside_filled_point_not_line
    {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a b:Fin 3→K) (hb:b≠0)
    (G:Finset I) (hG:G.card=3) (hpoint:∀i∈G,T.U i∈pointBank b)
    (X:I) (hX:X∉G) (hU:T.U X∈pointBank a):
    a∉K∙b := by
  intro he
  have hl:K∙a≤K∙b:=(Submodule.span_singleton_le_iff_mem _ _).mpr he
  have hUX:T.U X∈pointBank b:=fun j=>hl (hU j)
  have hcap:=exact_point_capacity3 h hI b hb (insert X G) (by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hUX
    · exact hpoint i hi)
  rw [Finset.card_insert_of_notMem hX,hG] at hcap
  omega

theorem span_line_ne_of_not_mem (x y:Fin 3→K) (h:x∉K∙y):K∙x≠K∙y:=by
  intro he
  apply h
  rw [←he]
  exact Submodule.mem_span_singleton_self _

/-- An isolated first-mode test supported on the plane plus X has its
literal held factor V_X in the physical pointbank of that test. -/
theorem isolated_X_in_pointBank
    {T:Tape} (h:T.BrentExact) (a r q p:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (hq:q≠0) (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀:Finset I) (hI₀:∀i∈I₀,wRow T r i=0)
    (X:I) (hX:X∈activeSlice T (Matrix.vecMulVec a r))
    (hα:T.alpha (Matrix.vecMulVec q p) X=1)
    (hs:∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0):
    T.V X∈pointBank q := by
  classical
  let A:=Matrix.vecMulVec q p
  let C:=Matrix.vecMulVec a r
  have hn:T.gamma C X≠0:=(Finset.mem_filter.mp hX).2
  have hkill (i:I) (hi:i≠X):T.gamma C i*T.alpha A i=0:=by
    by_cases hmem:i∈I₀
    · change T.gamma (Matrix.vecMulVec a r) i*T.alpha A i=0
      rw [gamma_outer_wRow,hI₀ i hmem,zero_dotProduct,zero_mul]
    · rw [hs i hmem hi,mul_zero]
  have he:T.gamma C X • T.V X=A*C:=by
    rw [←h.mul_cycleAC A C,Finset.sum_eq_single X]
    · rw [hα,mul_one]
    · intro i hi hine
      rw [hkill i hine,zero_smul]
    · simp
  apply (Submodule.smul_mem_iff _ hn).mp
  rw [he,show A=Matrix.vecMulVec q p from rfl,show C=Matrix.vecMulVec a r from rfl,
    Matrix.vecMulVec_mul_vecMulVec]
  exact outer_in_pointBank q _

#print axioms point_scalar_zero
#print axioms eval_outer_scalar
#print axioms native_selector_scalar_zero
#print axioms outer_in_pointBank
#print axioms outside_filled_point_not_line
#print axioms span_line_ne_of_not_mem
#print axioms isolated_X_in_pointBank
end M3OneMiss
