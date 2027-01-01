import RegularLiteralD8
/-! A zero literal D generator gives a physical singleton alpha
tester. Arbitrary B=k⊗s identifies both A_i=V_i k⊗r_i and
W_i=k⊗r_i exactly, without lifting a projected native minimum. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem literal_alpha_native_outer
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (k s:Fin 3→K) (hV:∀ i∉G,(T.V i).mulVec k=0) (A:Matrix (Fin 3) (Fin 3) K) :
    ∑ i:G,(T.alpha A i.val*dotProduct s ((T.V i.val).mulVec k))•T.W i.val=
      Matrix.vecMulVec k (Matrix.vecMul s A):=by
  let B:=Matrix.vecMulVec k s
  have hh:=h.mul_eq A B
  have he:∀ i:I,T.beta B i=dotProduct s ((T.V i).mulVec k):=fun i=>beta_outer_column_eval T k s i
  simp_rw [he] at hh
  rw [←Finset.sum_subset (Finset.subset_univ G) (fun i _ hi=>by rw [hV i hi,dotProduct_zero,mul_zero,zero_smul]),Finset.sum_subtype G (fun _=>Iff.rfl)] at hh
  rwa [show B=Matrix.vecMulVec k s from rfl,Matrix.vecMulVec_mul] at hh

theorem outer_left_injective (k:Fin 3→K) (hk:k≠0):Function.Injective (Matrix.vecMulVec k : (Fin 3→K)→Matrix (Fin 3) (Fin 3) K):=by
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hk
  intro r s he
  funext j
  exact mul_left_cancel₀ hp (congrFun (congrFun he p) j)

theorem literal_singleton_outer
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (k:Fin 3→K) (hk:k≠0) (hV:∀ i∉G,(T.V i).mulVec k=0)
    (i:G) (A:Matrix (Fin 3) (Fin 3) K) (hA:retainedAlphaLin T G A=Pi.single i 1) :
    let v:=(T.V i.val).mulVec k
    v≠0∧∃ r:Fin 3→K,r≠0∧T.W i.val=Matrix.vecMulVec k r∧A=Matrix.vecMulVec v r:=by
  classical
  let v:=(T.V i.val).mulVec k
  have hA0:A≠0:=by
    intro hz;rw [hz,map_zero] at hA
    have hh:=congrFun hA i
    simp at hh
  have hh(s:Fin 3→K):Matrix.vecMulVec k (Matrix.vecMul s A)=dotProduct s v•T.W i.val:=by
    have he:=literal_alpha_native_outer h G k s hV A
    have ha(j:G):T.alpha A j.val=(Pi.single i (1:K):G→K) j:=by
      exact congrFun hA j
    simp_rw [ha,Pi.single_apply,ite_mul,zero_mul,ite_smul,zero_smul] at he
    simpa [v] using he.symm
  have hv:v≠0:=by
    intro hz;apply hA0
    ext p q
    have he:=hh (unitVec p)
    rw [hz,dotProduct_zero,zero_smul,show (0:Matrix (Fin 3) (Fin 3) K)=Matrix.vecMulVec k (0:Fin 3→K) by rw [Matrix.vecMulVec_zero]] at he
    have he0:=outer_left_injective k hk he
    simpa [unitVec,Matrix.single_one_vecMul,Matrix.row_apply] using congrFun he0 q
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hv
  let s:Fin 3→K:=Pi.single q (v q)⁻¹
  have hs:dotProduct s v=1:=by simp [s,single_dotProduct,inv_mul_cancel₀ hq]
  let r:=Matrix.vecMul s A
  have hW:=hh s
  rw [hs,one_smul] at hW
  have hAeq:A=Matrix.vecMulVec v r:=by
    ext p q
    have he:=hh (unitVec p)
    rw [←hW,←Matrix.vecMulVec_smul] at he
    have he0:=outer_left_injective k hk he
    have hh0:=congrFun he0 q
    simpa [unitVec,dotProduct_single_one,Matrix.single_one_vecMul,Matrix.row_apply,Matrix.vecMulVec_apply] using hh0
  exact ⟨hv,r,fun hz=>hA0 (by rw [hAeq,hz,Matrix.vecMulVec_zero]),hW.symm,hAeq⟩

theorem I4_singleton_row_nonorthogonal
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (G:Finset I) (hG:(Gᶜ).card=4) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (i:G) (v r:Fin 3→K) (hv:v≠0) (hr:r≠0)
    (hA:retainedAlphaLin T G (Matrix.vecMulVec v r)=Pi.single i 1) :dotProduct r a≠0:=by
  classical
  intro hz
  let J0:=activeSlice T (Matrix.vecMulVec a s)
  let A:=Matrix.vecMulVec v r
  let S:=activeSlice T.rotate A
  have hA0(j:I)(hj:j∈J0):T.alpha A j=0:=by
    have hU:=rankOne_support3_bank h a s ha hs (by simp) h3
    obtain ⟨b,hb⟩:=pointBank_outer_exists a (T.U j) (hU ▸ activeU_mem T J0 j hj)
    change Matrix.trace (Matrix.vecMulVec v r*T.U j)=0
    rw [hb,Matrix.vecMulVec_mul_vecMulVec,hz,zero_smul,Matrix.vecMulVec_zero,Matrix.trace_zero]
  have hsup:S⊆insert i.val (Gᶜ\J0):=by
    intro j hj
    by_cases hI:j∈G
    · have he:=congrFun hA ⟨j,hI⟩
      have hn:T.alpha A j≠0:=(Finset.mem_filter.mp hj).2
      change T.alpha A j=(Pi.single i (1:K):G→K) ⟨j,hI⟩ at he
      by_cases hji:j=i.val
      · simp [hji]
      · have hk:⟨j,hI⟩≠i:=fun eq=>hji (congrArg Subtype.val eq)
        rw [Pi.single_eq_of_ne hk] at he
        exact False.elim (hn he)
    · have hJ:j∉J0:=fun he=>(Finset.mem_filter.mp hj).2 (hA0 j he)
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr hI,hJ⟩)
  have hd:(Gᶜ\J0).card=1:=by rw [Finset.card_sdiff_of_subset (show J0⊆Gᶜ from hsub),hG,h3]
  have hb:3≤S.card:=by have hh:=rankOne_support_mass h.rotate v r hv hr;simpa [S,A] using hh
  have hcc:=Finset.card_le_card hsup
  have hi:i.val∉Gᶜ\J0:=fun he=>(Finset.mem_compl.mp (Finset.mem_sdiff.mp he).1) i.property
  rw [Finset.card_insert_of_notMem hi,hd] at hcc
  omega

#print axioms literal_singleton_outer
#print axioms I4_singleton_row_nonorthogonal
end M3Atoms
