import NormalRankOneSpace
import NormalTripleRowCoordinates
/-! Two independent alternating three by three forms have the common
centre / matched side-row normal chart.  The construction uses only the
linear cross-product identity, valid also in characteristic two. -/
namespace M3Foundation
open scoped BigOperators Matrix
open M3Conductor M3Native M3Pointcap
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def alternatingKernelVector (A:Matrix (Fin 3) (Fin 3) K):Fin 3→K:=![A 2 1,A 0 2,-A 0 1]

def alternatingFromKernel (v:Fin 3→K):Matrix (Fin 3) (Fin 3) K:=
  !![0,-v 2,v 1;v 2,0,-v 0;-v 1,v 0,0]

theorem alternating_from_kernel (A:Matrix (Fin 3) (Fin 3) K)
    (h:∃ a x y:K,A= !![0,a,y;-a,0,-x;-y,x,0]):
    A=alternatingFromKernel (alternatingKernelVector A):=by
  obtain ⟨a,x,y,rfl⟩:=h
  ext i j;fin_cases i <;>fin_cases j <;>simp [alternatingFromKernel,alternatingKernelVector]

theorem alternating_kernel_self (v:Fin 3→K):(alternatingFromKernel v).mulVec v=0:=by
  funext i;fin_cases i <;>simp [alternatingFromKernel,Matrix.mulVec,dotProduct,Fin.sum_univ_three]<;>ring

theorem alternating_kernel_swap (u v:Fin 3→K):
    (alternatingFromKernel u).mulVec v= -(alternatingFromKernel v).mulVec u:=by
  funext i;fin_cases i <;>simp [alternatingFromKernel,Matrix.mulVec,dotProduct,Fin.sum_univ_three]<;>ring

theorem alternating_pair_skew (v x y:Fin 3→K):
    dotProduct x ((alternatingFromKernel v).mulVec y)= -dotProduct y ((alternatingFromKernel v).mulVec x):=by
  simp [alternatingFromKernel,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem alternating_pair_self (v x:Fin 3→K):dotProduct x ((alternatingFromKernel v).mulVec x)=0:=by
  simp [alternatingFromKernel,Matrix.mulVec,dotProduct,Fin.sum_univ_three];ring

theorem alternating_kernel_zero_line (v x:Fin 3→K) (hv:v≠0)
    (h:(alternatingFromKernel v).mulVec x=0):x∈K∙v:=by
  obtain ⟨i,hi⟩:=exists_nonzero_coord hv
  have hcross(a b:Fin 3):v a*x b=x a*v b:=by
    have h0:=congrFun h 0
    have h1:=congrFun h 1
    have h2:=congrFun h 2
    simp [alternatingFromKernel,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at h0 h1 h2
    fin_cases a <;>fin_cases b
    · ring
    · change v 0*x 1=x 0*v 1;linear_combination h2
    · change v 0*x 2=x 0*v 2;linear_combination -h1
    · change v 1*x 0=x 1*v 0;linear_combination -h2
    · ring
    · change v 1*x 2=x 1*v 2;linear_combination h0
    · change v 2*x 0=x 2*v 0;linear_combination h1
    · change v 2*x 1=x 2*v 1;linear_combination -h0
    · ring
  refine Submodule.mem_span_singleton.mpr ⟨x i/v i,?_⟩
  funext j
  change (x i/v i)*v j=x j
  field_simp [hi]
  linear_combination -(hcross i j)

theorem linear_independent_pair_extend3 (u v:Fin 3→K)
    (h:LinearIndependent K (![u,v]:Fin 2→Fin 3→K)):
    ∃ z:Fin 3→K,LinearIndependent K (![u,v,z]:Fin 3→Fin 3→K)∧z∉Submodule.span K (Set.range (![u,v]:Fin 2→Fin 3→K)):=by
  let S:=Submodule.span K (Set.range (![u,v]:Fin 2→Fin 3→K))
  have hS:Module.finrank K S=2:=by rw [finrank_span_eq_card h,Fintype.card_fin]
  have ht:S≠⊤:=by intro he;rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hS;omega
  obtain ⟨z,_,hz⟩:=Set.not_subset.mp (show ¬ (⊤:Submodule K (Fin 3→K))≤S from fun he=>ht (top_le_iff.mp he))
  refine ⟨z,?_,hz⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
  change c 0 • u+c 1 • v+c 2 • z=0 at he
  have hcz:c 2=0:=by
    by_contra hn
    have hmem:c 2 • z∈S:=by
      have hm:c 0 • u+c 1 • v∈S:=S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨0,rfl⟩)) (S.smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))
      have hneg:c 2 • z= -(c 0 • u+c 1 • v):=eq_neg_iff_add_eq_zero.mpr (by rw [add_comm];exact he)
      rw [hneg]
      exact S.neg_mem hm
    apply hz
    have hh:=S.smul_mem (c 2)⁻¹ hmem
    rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at hh
  rw [hcz,zero_smul,add_zero] at he
  have hpair:(∑ i:Fin 2,(![c 0,c 1]:Fin 2→K) i • (![u,v]:Fin 2→Fin 3→K) i)=0:=by simpa [Fin.sum_univ_two] using he
  have hh:=Fintype.linearIndependent_iff.mp h _ hpair
  fin_cases j <;> first | exact hh 0 | exact hh 1 | exact hcz

theorem alternating_pair_matching (u v:Fin 3→K)
    (h:LinearIndependent K (![u,v]:Fin 2→Fin 3→K)):
    ∃ (x rows:Fin 3→Fin 3→K),LinearIndependent K x∧LinearIndependent K rows∧
      (alternatingFromKernel u).mulVec (x 0)=rows 0∧(alternatingFromKernel u).mulVec (x 1)=0∧
      (alternatingFromKernel u).mulVec (x 2)=rows 1∧(alternatingFromKernel v).mulVec (x 0)=0∧
      (alternatingFromKernel v).mulVec (x 1)=rows 0∧(alternatingFromKernel v).mulVec (x 2)=rows 2:=by
  classical
  have hv:v≠0:=(linearIndependent_fin2.mp h).1
  have hu:u≠0:=h.ne_zero 0
  have hpair:LinearIndependent K (![v,-u]:Fin 2→Fin 3→K):=by
    have hh:=h.comp (Equiv.swap (0:Fin 2) 1) (Equiv.swap (0:Fin 2) 1).injective
    have he:=hh.units_smul (fun j=>if j=0 then 1 else -1)
    convert he using 1
    funext j;fin_cases j <;>simp [Equiv.swap_apply_def]
  obtain ⟨z,hz,hzspan⟩:=linear_independent_pair_extend3 v (-u) hpair
  let w:=(alternatingFromKernel u).mulVec v
  have hw:w≠0:=by
    intro h0
    have hm:=alternating_kernel_zero_line u v hu h0
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
    have he:(∑ j:Fin 2,(![c,-1]:Fin 2→K) j • (![u,v]:Fin 2→Fin 3→K) j)=0:=by
      simp [Fin.sum_univ_two,hc]
    have hh:=Fintype.linearIndependent_iff.mp h _ he 1
    simp at hh
  have hW0:dotProduct v w=0:=alternating_pair_self u v
  have hW1:dotProduct (-u) w=0:=by
    rw [neg_dotProduct,alternating_pair_skew u u v,alternating_kernel_self,dotProduct_zero,neg_zero,neg_zero]
  have hsz:dotProduct z w≠0:=by
    intro he
    apply hzspan
    let D:=dotLin w
    have hD:(dotLin w).ker≠⊤:=fun hh=>hw (dotLin_injective (by simpa using LinearMap.ker_eq_top.mp hh))
    have hdim:Module.finrank K D.ker=2:=normal_perp_dim_two w hw
    have hle:Submodule.span K (Set.range (![v,-u]:Fin 2→Fin 3→K))≤D.ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      fin_cases j
      · exact (dotProduct_comm _ _).trans hW0
      · exact (dotProduct_comm _ _).trans hW1
    have hEq:Submodule.span K (Set.range (![v,-u]:Fin 2→Fin 3→K))=D.ker:=by
      apply Submodule.eq_of_le_of_finrank_le hle
      rw [hdim,finrank_span_eq_card hpair,Fintype.card_fin]
    rw [hEq]
    exact LinearMap.mem_ker.mpr ((dotProduct_comm _ _).trans he)
  let a:=(alternatingFromKernel u).mulVec z
  let b:=(alternatingFromKernel v).mulVec z
  have ha0:dotProduct v a= -dotProduct z w:=alternating_pair_skew u v z
  have ha1:dotProduct u a=0:=by rw [alternating_pair_skew u u z,alternating_kernel_self,dotProduct_zero,neg_zero]
  have hb0:dotProduct v b=0:=by rw [alternating_pair_skew v v z,alternating_kernel_self,dotProduct_zero,neg_zero]
  have hb1:dotProduct u b=dotProduct z w:=by
    rw [alternating_pair_skew v u z,← neg_eq_iff_eq_neg.mpr (alternating_kernel_swap u v),dotProduct_neg,neg_neg]
  have hrow:LinearIndependent K (![w,a,b]:Fin 3→Fin 3→K):=by
    apply Fintype.linearIndependent_iff.mpr
    intro c he j
    simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons] at he
    change c 0 • w+c 1 • a+c 2 • b=0 at he
    have hh:=congrArg (dotLin v) he
    change dotProduct v (c 0 • w+c 1 • a+c 2 • b)=dotProduct v 0 at hh
    rw [dotProduct_zero,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,hW0,ha0,hb0] at hh
    simp [smul_eq_mul] at hh
    have h1:c 1=0:=hh.resolve_right hsz
    have huW:dotProduct u w=0:=by simpa [neg_dotProduct] using hW1
    have hh:=congrArg (dotLin u) he
    change dotProduct u (c 0 • w+c 1 • a+c 2 • b)=dotProduct u 0 at hh
    rw [dotProduct_zero,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_smul,huW,ha1,hb1] at hh
    simp [smul_eq_mul] at hh
    have h2:c 2=0:=hh.resolve_right hsz
    rw [h1,h2,zero_smul,zero_smul,add_zero,add_zero] at he
    have h0:c 0=0:=(smul_eq_zero.mp he).resolve_right hw
    fin_cases j <;>assumption
  refine ⟨![v,-u,z],![w,a,b],hz,hrow,rfl,?_,rfl,?_,?_,rfl⟩
  · change (alternatingFromKernel u).mulVec (-u)=0
    rw [Matrix.mulVec_neg,alternating_kernel_self,neg_zero]
  · exact alternating_kernel_self v
  · change (alternatingFromKernel v).mulVec (-u)=w
    rw [Matrix.mulVec_neg,alternating_kernel_swap v u,neg_neg]

#print axioms alternating_pair_matching
end M3Foundation
