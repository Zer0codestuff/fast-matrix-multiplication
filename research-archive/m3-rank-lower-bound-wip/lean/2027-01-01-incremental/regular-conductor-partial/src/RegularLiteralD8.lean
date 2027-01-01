import RegularI4AlphaInjective
/-! Abstract rank-nullity for the literal responder bank of the q5
rank-four projected profile. The retained physical alpha synthesis
fills its kernel and the generic physical quotient is injective on
the entire literal D bank. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I X Y:Type*} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup X] [Module K X] [FiniteDimensional K X]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

theorem exact_literal_bank_kernel_of_projection
    {G:Finset I} (A:Matrix (Fin 3) (Fin 3) K→ₗ[K](G→K)) (hA:Function.Injective A)
    (D:(G→K)→ₗ[K]X) (P:X→ₗ[K]Y)
    (hG:G.card=17) (hAD:A.range≤D.ker) (hproj:8≤Module.finrank K (D.range.map P)) :
    Module.finrank K D.range=8∧D.ker=A.range∧Function.Injective (P.domRestrict D.range) :=by
  have hAd:Module.finrank K A.range=9:=by rw [LinearMap.finrank_range_of_inj hA,Module.finrank_matrix,Fintype.card_fin,Module.finrank_self]
  have hdl:=Submodule.finrank_mono hAD
  have hdim:=D.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hdim
  have hmap:=Submodule.finrank_map_le P D.range
  have hd:Module.finrank K D.range=8:=by omega
  have hker:D.ker=A.range:= (Submodule.eq_of_le_of_finrank_le hAD (by omega)).symm
  let P':D.range→ₗ[K]Y:=P.domRestrict D.range
  have hP':Module.finrank K P'.range=8:=by
    rw [LinearMap.range_domRestrict]
    omega
  have hp:=P'.finrank_range_add_finrank_ker
  rw [hP',hd] at hp
  refine ⟨hd,hker,?_⟩
  change Function.Injective P'
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

-- Literal matrix-valued responder coordinates after deleting the
-- distinguished physical row. The axes really are fixed coordinates;
-- changing gauge is handled outside this native dimension theorem.
def dropResponseRows (axes:Fin 2→Fin 3) : Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 2×Fin 3→K) where
  toFun M:=fun ij=>M (axes ij.1) ij.2
  map_add' X Y:=rfl
  map_smul' t X:=rfl

noncomputable def literalDMap
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (G:Finset I) (axes:Fin 2→Fin 3) (k:Fin 3→K) :
    (G→K)→ₗ[K]Matrix (Fin 2×Fin 3) (Fin 3) K:=
  bankMap (fun i:G=>Matrix.vecMulVec (dropResponseRows axes (T.W i.val)) ((T.V i.val).mulVec k))

theorem retained_alpha_literalD_kernel
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) [Infinite K]
    (G:Finset I) (axes:Fin 2→Fin 3) (k:Fin 3→K) (haxes:∀ j,k (axes j)=0)
    (hV:∀ i∉G,(T.V i).mulVec k=0) :
    (retainedAlphaLin T G).range≤(literalDMap T G axes k).ker:=by
  rintro _ ⟨A,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext ij q
  let s:=unitVec (K:=K) q
  let B:=Matrix.vecMulVec k s
  have hh:=h.mul_eq A B
  have hsum : (∑ i,(T.alpha A i*T.beta B i)•T.W i)=∑ i:G,(T.alpha A i.val*T.beta B i.val)•T.W i.val:=by
    rw [←Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.alpha A i*T.beta B i)•T.W i)]
    symm
    apply Finset.sum_subset (Finset.subset_univ G)
    intro i hi hnot
    have hb:T.beta B i=0:=by rw [show T.beta B i=dotProduct s ((T.V i).mulVec k) from beta_outer_column_eval T k s i,hV i hnot,dotProduct_zero]
    rw [hb,mul_zero,zero_smul]
  rw [hsum] at hh
  have he:=congrFun (congrFun hh (axes ij.1)) ij.2
  have hProd:(B*A) (axes ij.1) ij.2=0:=by rw [show B=Matrix.vecMulVec k s from rfl,Matrix.vecMulVec_mul,Matrix.vecMulVec_apply,haxes,zero_mul]
  rw [hProd] at he
  have hb (i:I):T.beta B i=((T.V i).mulVec k) q:=by
    rw [show T.beta B i=dotProduct s ((T.V i).mulVec k) from beta_outer_column_eval T k s i]
    simp [s,unitVec,dotProduct_single_one]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,hb] at he
  simp only [literalDMap,bankMap,retainedAlphaLin,dropResponseRows,supportRestrict,Matrix.vecMulVec_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,MatrixTape.alphaLin_apply,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,Matrix.zero_apply]
  change (∑ i:G,T.alpha A i.val*(T.W i.val (axes ij.1) ij.2*((T.V i.val).mulVec k) q))=0
  simpa [mul_assoc,mul_comm,mul_left_comm] using he

#print axioms exact_literal_bank_kernel_of_projection
#print axioms retained_alpha_literalD_kernel
end M3Atoms
