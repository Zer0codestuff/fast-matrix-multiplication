import RegularI5PureGroupSize
import RegularI5HalfD6
import RegularI5InactiveCancel
import RegularI5InactiveSingle
/-! Unified pure-group profile allowing zero or one inactive label.
The union of the pure group and inactive labels has exactly four
labels and supports exactly one retained physical tester. Its active
U factors have rank at least two but exterior rank one. This is the
shared input to the final seven-label terminal. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem I5_pure_group_unified_profile
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (G J:Finset I) (hG:Gᶜ.card=5) (hG16:G.card=16) (hJG:J⊆G)
    (a s k v f u w:Fin 3→K) (ha:a≠0) (hs:s≠0) (hk:k≠0) (hv:v≠0)
    (hf:dotProduct f v≠0) (hu:u≠0) (hw:w∉K∙u)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (hsub:activeSlice T (Matrix.vecMulVec a s)⊆Gᶜ)
    (hV:∀ i∉G,(T.V i).mulVec k=0) (hU:∀ i∉G,Matrix.vecMul k (T.U i)=0)
    (hDir:∀ i∈J,(T.V i).mulVec k∈K∙v) (hNZ:∀ i∈J,(T.V i).mulVec k≠0)
    (hExt:∀ i∈G,Matrix.vecMul k (T.U i)≠0)
    (hBU:∀ i∈G,(T.V i).mulVec k∈K∙v→T.beta (Matrix.vecMulVec u f) i=0)
    (hBW:∀ i∈G,(T.V i).mulVec k∈K∙v→T.beta (Matrix.vecMulVec w f) i=0)
    (d:ℕ) (hd:1≤d∧d≤2) (C:Fin d→Matrix (Fin 3) (Fin 3) K) (e:Fin d→J)
    (hC:∀ j,(C j).mulVec k=0∧Matrix.vecMul k (C j)=0)
    (hOff:∀ j i,i∈G→i∉J→(T.V i).mulVec k=0∨T.gamma (C j) i=0)
    (hDelta:∀ j l,T.gamma (C j) (e l).val=if j=l then 1 else 0)
    (axes:Fin 2→Fin 3) (haxes:∀ j,k (axes j)=0)
    (hD:6≤Module.finrank K (literalDMap T G axes k).range)
    (hDJ:Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G J)).range≤d+1):
    let Z:=inactiveLiteralLabels T G k
    Module.finrank K (literalDMap T G axes k).range=6 ∧ d=1 ∧
      (J∪Z).card=4 ∧ 2≤Module.finrank K (labelSpan (K:=K) T.U J) ∧
      Module.finrank K ((labelSpan (K:=K) T.U J).map (leftApply (Q:=Fin 3) k))=1∧
      Module.finrank K (retainedAlphaSupport T G (J∪Z))=1:=by
  classical
  let Z:=inactiveLiteralLabels T G k
  let L:=J∪Z
  let U:=labelSpan (K:=K) T.U J
  let P:=leftApply (Q:=Fin 3) k
  have hZG:Z⊆G:=by unfold Z inactiveLiteralLabels;exact Finset.filter_subset _ _
  have hZ(i:I)(hi:i∈Z):(T.V i).mulVec k=0:=(Finset.mem_filter.mp hi).2
  have hLG:L⊆G:=Finset.union_subset hJG hZG
  have hDis:Disjoint J Z:=Finset.disjoint_left.mpr fun i hi hz=>hNZ i hi (hZ i hz)
  have hLC:L.card=J.card+Z.card:=Finset.card_union_of_disjoint hDis
  have hDirL(i:I)(hi:i∈L):(T.V i).mulVec k∈K∙v:=by
    rcases Finset.mem_union.mp hi with hi|hi
    · exact hDir i hi
    · rw [hZ i hi];exact Submodule.zero_mem _
  have hD6:=I5_pure_group_literal_bank_six hm hi hAtoms G J hG hG16 hJG a s k v f u w ha hs hk hv hf hu hw h3 hsub hV hU hDir hNZ hExt
    (fun i hi=>hBU i (hJG hi) (hDir i hi)) (fun i hi=>hBW i (hJG hi) (hDir i hi)) d hd C e hC hOff hDelta axes haxes hD hDJ
  have hIn:=I5_literal_inactive_budget hm.1 G hG16 k hk axes haxes hV hD
  change Module.finrank K (literalDMap T G axes k).range+Z.card≤7 at hIn
  have hZ1:Z.card≤1:=by omega
  have hLrank:Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G L)).range≤d+1:=by
    rw [literal_group_rank_add_inactive T G J Z hJG hZG axes k hZ]
    exact hDJ
  have hMass:=I5_right_group_point_test_dim_le_one hm.1 G L hG hLG a s k v f u w ha hs hk hv hf hu hw h3 hsub hV hDirL
    (fun i hi=>hBU i (hLG hi) (hDirL i hi)) (fun i hi=>hBW i (hLG hi) (hDirL i hi))
  have hAi:=retainedAlpha_injective_of_omitted_V_kernel hm.1 G k hk hV
  have hAD:=retained_alpha_literalD_kernel hm.1 G axes k haxes hV
  have hLift:=retainedAlphaSupport_dim_bound T G L hLG hG16 hAi axes k hAD
  change L.card+Module.finrank K (literalDMap T G axes k).range≤Module.finrank K (retainedAlphaSupport T G L)+Module.finrank K ((literalDMap T G axes k).comp (extendJToG (K:=K) G L)).range+7 at hLift
  change Module.finrank K (retainedAlphaSupport T G L)≤1 at hMass
  have hLupper:L.card≤d+3:=by omega
  by_cases hZ0:Z.card=0
  · have hAll(i:I)(hi:i∈G):(T.V i).mulVec k≠0:=by
      intro hz
      have hh:i∈Z:=Finset.mem_filter.mpr ⟨hi,hz⟩
      exact (Finset.notMem_empty _) ((Finset.card_eq_zero.mp hZ0) ▸ hh)
    have hOffZ(j:Fin d)(i:I)(hi:i∈G)(hn:i∉J):T.gamma (C j) i=0:=(hOff j i hi hn).resolve_left (hAll i hi)
    obtain ⟨hd1,hJ4,_,hAJ⟩:=I5_pure_group_size_exact hm hi hAtoms G J hG hG16 hJG a s k v f u w ha hs hk hv hf hu hw h3 hsub hV hU hDir hNZ hExt hBU hBW d hd C e hC hOffZ hDelta axes haxes hD hDJ
    subst d
    have hUr:=right_group_Urank_bound hm.1 G J hJG k v hv hV hDir hNZ 1 C e (fun j=>(hC j).1) hOffZ hDelta
    let i:=(e 0).val
    have hN:T.gamma (C 0) i≠0:=by change T.gamma (C 0) (e 0).val≠0;rw [hDelta,if_pos rfl];exact one_ne_zero
    have hPos:=literal_group_map_positive_of_label T J k i (e 0).property (hExt i (hJG (e 0).property))
    change Module.finrank K U+1≤J.card at hUr
    change 1≤Module.finrank K (U.map P) at hPos
    have hStrict:Module.finrank K (U.map P)+1<Module.finrank K U:=by
      by_contra! hBad
      exact I5_group_simple_compression_impossible hm hi hAtoms G J hG hJG a s k ha hs h3 hsub
        (C 0) (hC 0).2 hU (hOffZ 0) i (hJG (e 0).property) hN hBad
    have hUdim:2≤Module.finrank K U:=by omega
    have hPdim:Module.finrank K (U.map P)=1:=by omega
    have he:L=J:=by simp [L,Finset.card_eq_zero.mp hZ0]
    refine ⟨hD6,rfl,?_,hUdim,hPdim,?_⟩
    · change L.card=4
      rw [he]
      exact hJ4
    · change Module.finrank K (retainedAlphaSupport T G L)=1
      rw [he]
      exact hAJ
  have hZeq:Z.card=1:=by omega
  obtain ⟨z,hz⟩:=Finset.card_eq_one.mp hZeq
  have hzMem:z∈Z:=by rw [hz];simp
  have hzG:z∈G:=hZG hzMem
  have hz0:(T.V z).mulVec k=0:=hZ z hzMem
  have hUnique(i:I)(hi:i∈G)(hn:(T.V i).mulVec k=0):i=z:=by
    have hh:i∈Z:=Finset.mem_filter.mpr ⟨hi,hn⟩
    rw [hz] at hh
    exact Finset.mem_singleton.mp hh
  have hd1:d=1:=by
    by_contra hn
    have he:d=2:=by omega
    subst d
    exact I5_inactive_double_group_impossible hm hi hAtoms G J hG hJG (by omega) a s k v ha hs hv h3 hsub hV hU hDir hNZ hExt z hUnique C e hC hOff hDelta
  subst d
  obtain ⟨hJ3,hUr,hPr⟩:=I5_inactive_single_group_profile hm hi hAtoms G J hG hJG (by omega)
    a s k v ha hs hv h3 hsub hV hU hDir hNZ hExt z hzG hz0 hUnique C e hC hOff hDelta
  have hL4:L.card=4:=by omega
  have hAL:Module.finrank K (retainedAlphaSupport T G L)=1:=by omega
  exact ⟨hD6,rfl,hL4,by omega,hPr,hAL⟩

#print axioms I5_pure_group_unified_profile
end M3Atoms
