import RegularI5GroupCompression
/-! If there is a unique inactive label, a two-dimensional binary
right-group selector bank contains a nonzero test cancelling it.
With at most four active group members, the literal U span is at
most two, so this test has a simple retained subtotal. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_inactive_double_group_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hJG:J⊆G) (hJ:J.card≤4)
    (a s k v:Fin 3→K) (ha:a≠0) (hs:s≠0) (hv:v≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (z:I) (hZ:∀ i∈G,(T.V i).mulVec k=0→i=z)
    (C:Fin 2→Matrix (Fin 3) (Fin 3) K) (e:Fin 2→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→(T.V i).mulVec k=0∨T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0):False:=by
  classical
  have hUr:=right_group_Urank_bound_with_inactive hm.1 G J hJG k v hv hV hDir hNZ 2 C e (fun j=>(hC j).1) hOff hDelta
  let L:(Fin 2→K)→ₗ[K]Matrix (Fin 3) (Fin 3) K:=bankMap C
  let F:=((LinearMap.proj z).comp T.gammaLin).comp L
  have hF:Module.finrank K F.range≤1:=by simpa using Submodule.finrank_le F.range
  have hK:F.ker≠⊥:=by
    intro he
    have hh:=F.finrank_range_add_finrank_ker
    rw [he,finrank_bot,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hK
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hx0
  let C':=L x
  have hGamma(i:I):T.gamma C' i=∑ l,x l*T.gamma (C l) i:=by
    change T.gammaLin (∑ l,x l•C l) i=_
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,MatrixTape.gammaLin_apply]
  have hZ0:T.gamma C' z=0:=LinearMap.mem_ker.mp hx
  have hCZ(i:I)(hi:i∈G)(hn:i∉J):T.gamma C' i=0:=by
    by_cases hz:(T.V i).mulVec k=0
    · rwa [hZ i hi hz]
    · rw [hGamma]
      apply Finset.sum_eq_zero
      intro l hl
      rw [(hOff l i hi hn).resolve_left hz,mul_zero]
  have hC':Matrix.vecMul k C'=0:=by
    change Matrix.vecMul k (∑ l,x l•C l)=0
    simp only [Fin.sum_univ_two,Matrix.vecMul_add,Matrix.vecMul_smul,(hC 0).2,(hC 1).2,smul_zero,add_zero]
  have hN:T.gamma C' (e j).val≠0:=by
    rw [hGamma]
    simp [hDelta,hj]
  have hPos:=literal_group_map_positive_of_label T J k (e j).val (e j).property (hExt _ (hJG (e j).property))
  apply I5_group_simple_compression_impossible hm hi hAtoms G J hG hJG a s k ha hs h3 hsub C' hC' hU hCZ
    (e j).val (hJG (e j).property) hN
  omega

#print axioms I5_inactive_double_group_impossible
end M3Atoms
