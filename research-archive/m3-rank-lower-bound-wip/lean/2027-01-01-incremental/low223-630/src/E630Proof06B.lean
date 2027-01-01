import E630Proof06A
import Mathlib.LinearAlgebra.Matrix.Rank


/- Exact body of SliceRank630.lean; imports hoisted. -/
/-! Exact rank of the residual slice, including every parameter-degenerate
case and every field characteristic. Row operations avoid determinant division.
SOURCE DRAFT. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K]

theorem rank_sup_line630 {X:Type*} [AddCommGroup X] [Module K X] [Module.Finite K X]
    (S:Submodule K X) (v:X):
    Module.finrank K ↥(S⊔K∙v)=Module.finrank K S+(if v∈S then 0 else 1):=by
  classical
  by_cases hm:v∈S
  · have hle:K∙v≤S:=(Submodule.span_singleton_le_iff_mem _ _).mpr hm
    rw [sup_eq_left.mpr hle,if_pos hm,add_zero]
  · have hv:v≠0:=fun hz=>hm (hz.symm▸S.zero_mem)
    have hdis:Disjoint S (K∙v):=by
      apply Submodule.disjoint_def.mpr
      intro w hw hspan
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hspan
      by_cases hz:c=0
      · simpa [hz] using hc.symm
      · exact False.elim (hm ((Submodule.smul_mem_iff _ hz).mp (hc.symm▸hw)))
    have hd:=Submodule.finrank_sup_add_finrank_inf_eq S (K∙v)
    rw [hdis.eq_bot,finrank_bot,finrank_span_singleton hv] at hd
    rw [if_neg hm]
    omega

def baseRows630 (p:Params630 K) (x y z:K):Fin 3→Fin 7→K:=
  fun i=>(sliceMatrix630 p x y z).row (Fin.castAdd 4 i)

def rowExtra630 (y:K):Fin 7→K:=![0,0,0,0,0,y,0]

def rowBaseSpan630 (p:Params630 K) (x y z:K):Submodule K (Fin 7→K):=
  Submodule.span K (Set.range (baseRows630 p x y z))

theorem baseRows_independent630 (p:Params630 K) (x y z:K):
    LinearIndependent K (baseRows630 p x y z):=by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  have h0:=congrFun hc 0
  have h2:=congrFun hc 2
  simp [baseRows630,sliceMatrix630,Matrix.row,Pi.smul_apply,smul_eq_mul] at h0 h2
  have hc0:c 0=0:=by first | exact h0 | linear_combination h0 | linear_combination -h0
  have hc2:c 2=0:=by first | exact h2 | linear_combination h2 | linear_combination -h2
  have hc1:c 1=0:=by
    by_cases hx:x=0
    · have he:=congrFun hc 5
      simpa [baseRows630,sliceMatrix630,Matrix.row,Pi.smul_apply,smul_eq_mul,hc0,hc2,hx] using he
    · have he:=congrFun hc 4
      have hh:c 1*x=0:=by
        simpa [baseRows630,sliceMatrix630,Matrix.row,Pi.smul_apply,smul_eq_mul,hc0,hc2] using he
      exact (mul_eq_zero.mp hh).resolve_right hx
  fin_cases i <;> assumption

theorem rowExtra_mem_iff630 (p:Params630 K) (x y z:K):
    rowExtra630 y∈rowBaseSpan630 p x y z↔x*y=0:=by
  classical
  constructor
  · intro hm
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp (show rowExtra630 y∈Submodule.span K (Set.range (baseRows630 p x y z)) from hm)
    rw [Fin.sum_univ_three] at hc
    have h0:=congrFun hc 0
    have h2:=congrFun hc 2
    have h4:=congrFun hc 4
    have h5:=congrFun hc 5
    simp [baseRows630,sliceMatrix630,Matrix.row,rowExtra630,Pi.smul_apply,smul_eq_mul] at h0 h2 h4 h5
    have hc0:c 0=0:=by first | exact h0 | linear_combination h0 | linear_combination -h0
    have hc2:c 2=0:=by first | exact h2 | linear_combination h2 | linear_combination -h2
    by_cases hx:x=0
    · simp [hx]
    · have hh:c 1*x=0:=by simpa [hc0,hc2] using h4
      have hc1:c 1=0:=(mul_eq_zero.mp hh).resolve_right hx
      have hy:y=0:=by first | simpa [hc0,hc1,hc2] using h5 | simpa [hc0,hc1,hc2] using h5.symm
      simp [hy]
  · intro h
    rcases mul_eq_zero.mp h with hx|hy
    · have he:rowExtra630 y=y•baseRows630 p x y z 1:=by
        funext j;fin_cases j <;> simp [rowExtra630,baseRows630,sliceMatrix630,Matrix.row,hx,Pi.smul_apply,smul_eq_mul]
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩)
    · rw [hy]
      have he:rowExtra630 (0:K)=0:=by funext j;fin_cases j <;>simp [rowExtra630]
      rw [he];exact Submodule.zero_mem _

def rowMidSpan630 (p:Params630 K) (x y z:K):Submodule K (Fin 7→K):=
  rowBaseSpan630 p x y z⊔K∙rowExtra630 y

theorem rowSix_mem_iff630 (p:Params630 K) (x y z:K):
    (sliceMatrix630 p x y z).row 6∈rowMidSpan630 p x y z↔z=0:=by
  constructor
  · intro hm
    let f:(Fin 7→K)→ₗ[K]K:=
      { toFun:=fun v=>v 4-v 6
        map_add':=by intro u v; simp [Pi.add_apply];ring
        map_smul':=by intro c v; simp [Pi.smul_apply,smul_eq_mul];ring }
    have hbase:rowBaseSpan630 p x y z≤f.ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      fin_cases i <;> simp [f,baseRows630,sliceMatrix630,Matrix.row,LinearMap.sub_apply]
    have hex:K∙rowExtra630 y≤f.ker:=(Submodule.span_singleton_le_iff_mem _ _).mpr (by
      apply LinearMap.mem_ker.mpr
      simp [f,rowExtra630,LinearMap.sub_apply])
    have hh:=(sup_le hbase hex : rowMidSpan630 p x y z≤f.ker) hm
    have he:=LinearMap.mem_ker.mp hh
    simpa [f,sliceMatrix630,Matrix.row,LinearMap.sub_apply] using he
  · intro hz
    have he:(sliceMatrix630 p x y z).row 6=0:=by
      funext j;fin_cases j <;>simp [sliceMatrix630,Matrix.row,hz]
    rw [he];exact Submodule.zero_mem _

theorem rowSpan_formula630 (p:Params630 K) (x y z:K):
    Submodule.span K (Set.range (sliceMatrix630 p x y z).row)=
      rowMidSpan630 p x y z⊔K∙(sliceMatrix630 p x y z).row 6:=by
  let M:=sliceMatrix630 p x y z
  have hr3:M.row 3=rowExtra630 y-(p.z6*(1+y))•M.row 2:=by
    funext j;fin_cases j <;>simp [M,sliceMatrix630,Matrix.row,rowExtra630,Pi.smul_apply,smul_eq_mul] <;>ring
  have hr4:M.row 4=0:=by funext j;fin_cases j <;>simp [M,sliceMatrix630,Matrix.row]
  have hr5:M.row 5=(-p.z9)•M.row 6:=by
    funext j;fin_cases j <;>simp [M,sliceMatrix630,Matrix.row,Pi.smul_apply,smul_eq_mul] <;>ring
  have hbase:rowBaseSpan630 p x y z≤rowMidSpan630 p x y z⊔K∙M.row 6:=
    (show rowBaseSpan630 p x y z≤rowMidSpan630 p x y z from le_sup_left).trans le_sup_left
  have hex:rowExtra630 y∈rowMidSpan630 p x y z⊔K∙M.row 6:=
    (show rowMidSpan630 p x y z≤rowMidSpan630 p x y z⊔K∙M.row 6 from le_sup_left)
      ((show K∙rowExtra630 y≤rowMidSpan630 p x y z from le_sup_right)
        (Submodule.mem_span_singleton_self _))
  have hsix:M.row 6∈rowMidSpan630 p x y z⊔K∙M.row 6:=
    (show K∙M.row 6≤rowMidSpan630 p x y z⊔K∙M.row 6 from le_sup_right)
      (Submodule.mem_span_singleton_self _)
  have hzero(i:Fin 3):M.row (Fin.castAdd 4 i)∈rowMidSpan630 p x y z⊔K∙M.row 6:=
    hbase (Submodule.subset_span ⟨i,rfl⟩)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact hzero 0
    · exact hzero 1
    · exact hzero 2
    · change M.row 3∈rowMidSpan630 p x y z⊔K∙M.row 6
      rw [hr3]
      exact Submodule.sub_mem _ hex (Submodule.smul_mem _ _ (hzero 2))
    · change M.row 4∈rowMidSpan630 p x y z⊔K∙M.row 6
      rw [hr4];exact Submodule.zero_mem _
    · change M.row 5∈rowMidSpan630 p x y z⊔K∙M.row 6
      rw [hr5];exact Submodule.smul_mem _ _ hsix
    · exact hsix
  · have hbase':rowBaseSpan630 p x y z≤Submodule.span K (Set.range M.row):=by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨Fin.castAdd 4 i,rfl⟩
    have hex':rowExtra630 y∈Submodule.span K (Set.range M.row):=by
      have he:rowExtra630 y=M.row 3+(p.z6*(1+y))•M.row 2:=by rw [hr3];abel
      rw [he]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨3,rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2,rfl⟩))
    exact sup_le (sup_le hbase' ((Submodule.span_singleton_le_iff_mem _ _).mpr hex'))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨6,rfl⟩))

theorem slice_rank630 (p:Params630 K) (x y z:K):
    (sliceMatrix630 p x y z).rank=3+(if x*y≠0 then 1 else 0)+(if z≠0 then 1 else 0):=by
  classical
  rw [←Matrix.finrank_span_range_row,rowSpan_formula630,rank_sup_line630,rowSix_mem_iff630]
  change Module.finrank K ↥(rowBaseSpan630 p x y z⊔K∙rowExtra630 y)+_=_
  rw [rank_sup_line630,rowExtra_mem_iff630]
  have hbase:Module.finrank K (rowBaseSpan630 p x y z)=3:=by
    rw [rowBaseSpan630,finrank_span_eq_card (baseRows_independent630 p x y z),Fintype.card_fin]
  rw [hbase]
  by_cases hx:x*y=0 <;> by_cases hz:z=0 <;> simp [hx,hz]

#print axioms baseRows_independent630
#print axioms slice_rank630
end M3Low630
