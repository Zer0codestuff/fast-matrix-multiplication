import ThreeFourQuotient
/-! A rank-one dyad bank of span dimension at most three whose left
aggregate spans the physical 3-space has a basis of three dyads with
independent left vectors. Each nonzero coordinate of any left factor
forces its right factor into the corresponding basis line. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K I R : Type*} [Field K] [Fintype I] [Fintype R]

noncomputable def leftDualApply (f : Module.Dual K (Fin 3→K)) : Matrix (Fin 3) R K→ₗ[K](R→K) where
  toFun M := fun r=>f (fun p=>M p r)
  map_add' A B := by funext r; exact f.map_add _ _
  map_smul' c A := by funext r; exact f.map_smul c _

theorem leftDualApply_outer (f:Module.Dual K (Fin 3→K)) (a:Fin 3→K) (b:R→K) :
    leftDualApply f (Matrix.vecMulVec a b)=f a•b := by
  funext r
  change f (fun p=>a p*b r)=f a*b r
  rw [show (fun p=>a p*b r)=b r•a by funext p;simp [mul_comm],map_smul,smul_eq_mul,mul_comm]

theorem small_dyad_bank_structure (a:I→Fin 3→K) (b:I→R→K)
    (hb:∀ i,b i≠0) (hA:Submodule.span K (Set.range a)=⊤)
    (hspan:Module.finrank K (Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i)))≤3) :
    ∃ j:Fin 3→I,∃ e:Module.Basis (Fin 3) K (Fin 3→K),
      (∀ k,e k=a (j k)) ∧ ∀ i k,e.repr (a i) k≠0→b i∈K∙b (j k) := by
  classical
  have hd : Module.finrank K (Submodule.span K (Set.range a))=3 := by
    rw [hA,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  have he:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range a)
  rw [hd] at he
  obtain ⟨v,hv,hvSpan,hvLI⟩:=he
  choose j hj using hv
  let e:=Module.Basis.mk hvLI (by rw [hvSpan,hA])
  have hE (k:Fin 3):e k=a (j k) := by
    rw [show e k=v k from Module.Basis.mk_apply _ _ _]
    exact (hj k).symm
  let w:Fin 3→Matrix (Fin 3) R K:=fun k=>Matrix.vecMulVec (e k) (b (j k))
  have hcoord (k i:Fin 3):leftDualApply (e.coord k) (w i)=if k=i then b (j i) else 0 := by
    rw [show w i=Matrix.vecMulVec (e i) (b (j i)) from rfl,leftDualApply_outer,Module.Basis.coord_apply,Module.Basis.repr_self]
    simp [Finsupp.single_apply,eq_comm,ite_smul]
  have hwLI:LinearIndependent K w := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc k
    have hh:=congrArg (leftDualApply (e.coord k)) hc
    simp only [map_sum,map_smul,map_zero,hcoord,smul_ite,smul_zero] at hh
    have hh' : c k•b (j k)=0 := by simpa using hh
    exact (smul_eq_zero.mp hh').resolve_right (hb (j k))
  let W:=Submodule.span K (Set.range fun i=>Matrix.vecMulVec (a i) (b i))
  let W0:=Submodule.span K (Set.range w)
  have hW0:W0≤W := by
    apply Submodule.span_le.mpr
    rintro X ⟨k,rfl⟩
    change Matrix.vecMulVec (e k) (b (j k))∈W
    rw [hE]
    exact Submodule.subset_span ⟨j k,rfl⟩
  have hdim:Module.finrank K W0=3 := by rw [finrank_span_eq_card hwLI,Fintype.card_fin]
  have hEq:W0=W := Submodule.eq_of_le_of_finrank_le hW0 (by rw [hdim];exact hspan)
  refine ⟨j,e,hE,fun i k hik=>?_⟩
  have hle:W0≤(K∙b (j k)).comap (leftDualApply (e.coord k)) := by
    apply Submodule.span_le.mpr
    rintro X ⟨m,rfl⟩
    change leftDualApply (e.coord k) (w m)∈K∙b (j k)
    rw [hcoord]
    by_cases hkm:k=m
    · subst m;simp
    · rw [if_neg hkm];exact Submodule.zero_mem _
  have hm:Matrix.vecMulVec (a i) (b i)∈W0 := hEq.symm ▸ Submodule.subset_span ⟨i,rfl⟩
  have hh:=hle hm
  change leftDualApply (e.coord k) (Matrix.vecMulVec (a i) (b i))∈K∙b (j k) at hh
  rw [leftDualApply_outer,Module.Basis.coord_apply] at hh
  exact ((K∙b (j k)).smul_mem (e.repr (a i) k)⁻¹ hh |> fun hz=>by rwa [smul_smul,inv_mul_cancel₀ hik,one_smul] at hz)

#print axioms small_dyad_bank_structure
end M3Integration
