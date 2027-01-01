import RegularI5GroupMinimum
import RegularI5RightGroupRank
import RegularI5PureGroupMass
import RegularI5DoubleGroupFive
/-! The pure response group at f(theta)=0 has four labels, left
rank one, and excludes even a single inactive literal V evaluation.
The support lower uses the literal kernel defect, never a projected
native rank bound. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_pure_group_size_exact
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hG16:G.card=16) (hJG:J⊆G)
    (a s k v f u w:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hv:v≠0)
    (hf:dotProduct f v≠0) (hu:u≠0) (hw:w∉K∙u)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (hBU:∀ i∈G, (T.V i).mulVec k∈K∙v→T.beta (Matrix.vecMulVec u f) i=0)
    (hBW:∀ i∈G, (T.V i).mulVec k∈K∙v→T.beta (Matrix.vecMulVec w f) i=0)
    (d:ℕ) (hd:1≤d∧d≤2) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hD:6≤Module.finrank K (literalDMap T G axes k).range)
    (hDJ:Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).range≤d+1):
    d=1∧J.card=4∧(∀ i∈G,(T.V i).mulVec k≠0)∧
      Module.finrank K (retainedAlphaSupport T G J)=1:=by
  classical
  let Z:=inactiveLiteralLabels T G k
  let L:=J∪Z
  have hZG:Z⊆G:=Finset.filter_subset _ _
  have hZ(i:I)(hi:i∈Z):(T.V i).mulVec k=0:=(Finset.mem_filter.mp hi).2
  have hLG:L⊆G:=Finset.union_subset hJG hZG
  have hDis:Disjoint J Z:=Finset.disjoint_left.mpr fun i hi hz=>hNZ i hi (hZ i hz)
  have hLC:L.card=J.card+Z.card:=Finset.card_union_of_disjoint hDis
  have hDirL(i:I)(hi:i∈L):(T.V i).mulVec k∈K∙v:=by
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hDir i hi
    · rw [hZ i hi];exact Submodule.zero_mem _
  have hLrank:Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G L)).range≤d+1:=by
    rw [literal_group_rank_add_inactive T G J Z hJG hZG axes k hZ]
    exact hDJ
  have hMin:=I5_right_group_minimum hm hi hAtoms G J hG hJG a s k v ha hs hv h3 hsub hV hU hDir hNZ hExt d hd C e hC hOff hDelta
  have hMass:=I5_right_group_point_test_dim_le_one hm.1 G L hG hLG a s k v f u w ha hs hk hv hf hu hw h3 hsub hV hDirL
    (fun i hi=>hBU i (hLG hi) (hDirL i hi)) (fun i hi=>hBW i (hLG hi) (hDirL i hi))
  have hAi:=retainedAlpha_injective_of_omitted_V_kernel hm.1 G k hk hV
  have hAD:=retained_alpha_literalD_kernel hm.1 G axes k haxes hV
  have hLift:=retainedAlphaSupport_dim_bound T G L hLG hG16 hAi axes k hAD
  have hCard:J.card=d+3∧Z.card=0:=by
    rw [hLC] at hLift
    omega
  have hZ0:Z=∅:=Finset.card_eq_zero.mp hCard.2
  have hAll(i:I)(hi:i∈G):(T.V i).mulVec k≠0:=by
    intro he
    have hh:i∈Z:=Finset.mem_filter.mpr ⟨hi,he⟩
    rw [hZ0] at hh
    exact Finset.notMem_empty _ hh
  have hd1:d=1:=by
    by_contra hn
    have he:d=2:=by omega
    subst d
    exact I5_right_group_double_five_impossible hm.1 G J hG hJG (by omega) a s k v ha hs hv h3 hsub hV hU hDir hNZ hExt C e hC hOff hDelta
  have hE:Module.finrank K (retainedAlphaSupport T G J)=1:=by
    have he:L=J:=by simp [L,hZ0]
    rw [he] at hMass hLift
    omega
  exact ⟨hd1,by omega,hAll,hE⟩

#print axioms I5_pure_group_size_exact
end M3Atoms
