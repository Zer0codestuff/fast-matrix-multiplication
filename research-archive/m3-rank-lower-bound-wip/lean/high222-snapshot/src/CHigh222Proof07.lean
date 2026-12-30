import CHigh222Proof06
import TwinLinear

/-! Canonical source body: HighCellCap -/

/-! A literal rank-three graph through a physical columnplane,
intersected with a physical rowplane, has dimension at most two.
The quotient injectivity follows from disjointness with the old
pointbank; no choice of a matrix graph chart is required. -/
open scoped Matrix BigOperators
namespace M3High222
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Twin
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem normal_common_kernel (p w a:(Fin 3→K)) (hp:p≠0) (hw:w∉K∙p)
    (ha:a≠0) (hpa:dotProduct p a=0) (hwa:dotProduct w a=0):
    ∀ x:(Fin 3→K),dotProduct p x=0→dotProduct w x=0→x∈K∙a:=by
  let f:(Fin 3→K)→ₗ[K] K×K:=(dotLin p).prod (dotLin w)
  have hp':dotLin p≠0:=fun he=>hp (dotLin_injective (by simpa using he))
  have hnp:∀c:K,dotLin w≠c • dotLin p:=by
    intro c he
    apply hw
    have he':dotLin w=dotLin (c • p):=by rw [map_smul];exact he
    exact Submodule.mem_span_singleton.mpr ⟨c,(dotLin_injective he').symm⟩
  have hsurj:=pairForm_surjective (dotLin p) (dotLin w) hp' hnp
  have hdim:=LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_prod,
    Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  have h1:Module.finrank K f.ker=1:=by omega
  have hA:a∈f.ker:=by
    apply LinearMap.mem_ker.mpr
    change (dotProduct p a,dotProduct w a)=(0,0)
    simp [hpa,hwa]
  have he:K∙a=f.ker:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hA) (by rw [h1,finrank_span_singleton ha])
  intro x hx hy
  rw [he]
  apply LinearMap.mem_ker.mpr
  change (dotProduct p x,dotProduct w x)=(0,0)
  simp [hx,hy]

theorem leftApply_row_mem (p:(Fin 3→K)) (R:Submodule K (Fin 3→K)) (M:(Matrix (Fin 3) (Fin 3) K)) (hM:M∈rowOnlyBank R):
    leftApply p M∈R:=by
  have he:leftApply p M=∑ i:Fin 3,p i • M i:=by
    rw [leftApply_eq_vecMul]
    funext j
    simp [Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (hM i))

theorem column_row_cell_cap (p w a:(Fin 3→K)) (hp:p≠0) (hw:w∉K∙p)
    (ha:a≠0) (hpa:dotProduct p a=0) (hwa:dotProduct w a=0)
    (X Y:Submodule K (Matrix (Fin 3) (Fin 3) K)) (R:Submodule K (Fin 3→K))
    (hX:X≤columnBank (dotLin p).ker) (hX0:Disjoint X (pointBank a))
    (hY:Y≤rowOnlyBank R):
    Module.finrank K (X⊓Y:Submodule K (Matrix (Fin 3) (Fin 3) K))≤Module.finrank K R:=by
  let E:Submodule K (Matrix (Fin 3) (Fin 3) K):=X⊓Y
  let f:E→ₗ[K]R:=
    { toFun:=fun M=>⟨leftApply w M.val,leftApply_row_mem w R M.val (hY M.property.2)⟩
      map_add':=by intro M N;apply Subtype.ext;exact (leftApply w).map_add _ _
      map_smul':=by intro c M;apply Subtype.ext;exact (leftApply w).map_smul _ _ }
  have hzero:∀M:E,f M=0→M=0:=by
    intro M hM
    apply Subtype.ext
    have hwM:leftApply w M.val=0:=congrArg Subtype.val hM
    have hpM:M.val∈columnBank (dotLin p).ker:=hX M.property.1
    have hpt:M.val∈pointBank a:=by
      intro j
      apply normal_common_kernel p w a hp hw ha hpa hwa
      · exact LinearMap.mem_ker.mp (hpM j)
      · rw [leftApply_eq_vecMul] at hwM
        simpa [Matrix.vecMul] using congrFun hwM j
    exact Submodule.disjoint_def.mp hX0 _ M.property.1 hpt
  have hi:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro M hM
    exact by simpa using hzero M (LinearMap.mem_ker.mp hM)
  exact LinearMap.finrank_le_finrank_of_injective hi

#print axioms normal_common_kernel
#print axioms column_row_cell_cap
end M3High222
