import CHigh222Proof11

/-! Canonical source body: HighFourBlocks -/

/-! Four independent cell lower bounds. A left covector killing the
other physical U plane and a right vector killing the other V rowplane
reduce the native outer test to a nonzero scalar identity on Q. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem beta_rightCol (T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)) (s x:(Fin 3 → K)) (i:I):
    T.beta (Matrix.vecMulVec s x) i=dotProduct ((T.V i).mulVec s) x:=by
  rw [dotProduct_comm]
  exact M3Twin.alpha_outer_eval T.rotate s x i

theorem leftApply_outer (p a r:(Fin 3 → K)):
    leftApply p (Matrix.vecMulVec a r)=dotProduct p a • r:=by
  rw [leftApply_eq_vecMul]
  funext j
  simp [Matrix.vecMul,dotProduct,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]

theorem four_block_cell_lower {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.BrentExact)
    (a r p s:(Fin 3 → K)) (hpa:dotProduct p a≠0) (hrs:dotProduct r s≠0)
    (N G H:Finset I) (hn:activeSlice T (Matrix.vecMulVec a r)⊆N)
    (hU:∀i∈N,i∉G → leftApply p (T.U i)=0)
    (hV:∀i∈N,i∉H→(T.V i).mulVec s=0):3≤(G∩H).card:=by
  classical
  let C:=Matrix.vecMulVec a r
  let L:=G∩H
  let R:=labelSpan (K:=K) (fun i:I=>leftApply p (T.U i)) L
  let k:=dotProduct p a*dotProduct r s
  have hk:k≠0:=mul_ne_zero hpa hrs
  have hspan:∀x:(Fin 3 → K),k • x∈R:=by
    intro x
    let B:=Matrix.vecMulVec s x
    have he:leftApply p (C*B)=k • x:=by
      rw [show C*B=dotProduct r s • Matrix.vecMulVec a x by
        simp [C,B,Matrix.vecMulVec_mul_vecMulVec]]
      rw [map_smul,leftApply_outer,smul_smul]
      change _ • x=(dotProduct p a*dotProduct r s) • x
      rw [mul_comm (dotProduct r s)]
    rw [←he,←hT.mul_cycleCB C B,map_sum]
    simp_rw [map_smul]
    have hz:∀i:I,i∉L→(T.beta B i*T.gamma C i) • leftApply p (T.U i)=0:=by
      intro i hi
      by_cases hN:i∈N
      · by_cases hiG:i∈G
        · have hiH:i∉H:=fun h=>hi (Finset.mem_inter.mpr ⟨hiG,h⟩)
          have hv:=hV i hN hiH
          have hb:T.beta B i=0:=by rw [show B=Matrix.vecMulVec s x from rfl,beta_rightCol,hv,zero_dotProduct]
          rw [hb,zero_mul,zero_smul]
        · rw [hU i hN hiG,smul_zero]
      · have hc:T.gamma C i=0:=by
          by_contra hh;exact hN (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
        rw [hc,mul_zero,zero_smul]
    rw [←Finset.sum_subset (Finset.subset_univ L) (fun i _ hi=>hz i hi)]
    exact weighted_label_sum_mem _ L _
  have htop:R=⊤:=by
    apply top_unique
    intro x hx
    exact (Submodule.smul_mem_iff _ hk).mp (hspan x)
  let f:({i // i∈L} → K)→ₗ[K](Fin 3 → K):=bankMap (fun i:{i // i∈L}=>leftApply p (T.U i))
  have hf:f.range=R:=bankMap_range _
  have hdim:=LinearMap.finrank_range_add_finrank_ker f
  rw [hf,htop,finrank_top,Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin,Fintype.card_coe] at hdim
  change 3≤L.card
  omega

theorem four_cells_impossible {T:(MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)} (hT:T.BrentExact) (a r:(Fin 3 → K))
    (G H:Fin 2 → Finset I) (he:G 0∪G 1=H 0∪H 1)
    (hG:Disjoint (G 0) (G 1)) (hH:Disjoint (H 0) (H 1))
    (hN:(G 0∪G 1).card=10) (hn:activeSlice T (Matrix.vecMulVec a r)⊆G 0∪G 1)
    (hp:∀g,∃p:(Fin 3 → K),dotProduct p a≠0∧∀i∈G 0∪G 1,i∉G g → leftApply p (T.U i)=0)
    (hs:∀h,∃s:(Fin 3 → K),dotProduct r s≠0∧∀i∈G 0∪G 1,i∉H h→(T.V i).mulVec s=0):False:=by
  have hcell:∀g h,3≤(cell G H g h).card:=by
    intro g h
    obtain ⟨p,hpa,hU⟩:=hp g
    obtain ⟨s,hrs,hV⟩:=hs h
    exact four_block_cell_lower hT a r p s hpa hrs _ _ _ hn hU hV
  have h6:∀g,6≤(G g).card:=by
    intro g
    have hd:Disjoint (cell G H g 0) (cell G H g 1):=hH.mono Finset.inter_subset_right Finset.inter_subset_right
    have hec:=congrArg Finset.card (group_cell_cover G H he g)
    rw [Finset.card_union_of_disjoint hd] at hec
    have h0:=hcell g 0
    have h1:=hcell g 1
    omega
  rw [Finset.card_union_of_disjoint hG] at hN
  have h0:=h6 0;have h1:=h6 1
  omega

#print axioms four_block_cell_lower
#print axioms four_cells_impossible
end M3High222
