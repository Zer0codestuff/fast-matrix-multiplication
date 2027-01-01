import SecondZeroSubcodeCapacity
import NativePartialPair
import GenericPairProjection
/-! An arbitrary literal V subspace of rank at most three generated
by labels has at most a one-dimensional eta-row kernel, simply by the
generic independent-pair wedge guard. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

def etaLiteralRowKernel (K0:Submodule K (Matrix (Fin 3) (Fin 3) K)) (eta:Fin 3→K) :
    Submodule K (Fin 3→K):=K0.comap (outerColumnLin eta)

theorem eta_column_wedge_zero (eta r:Fin 3→K) : columnWedge eta (Matrix.vecMulVec eta r)=0:=by
  funext k
  obtain ⟨p,q,s⟩:=k
  simp [columnWedge,Matrix.vecMulVec_apply]
  ring

theorem outerColumnLin_injective_fin3 (eta:Fin 3→K) (heta:eta≠0) :
    Function.Injective (outerColumnLin (P:=Fin 3) eta) := by
  obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord heta
  intro r s he
  funext j
  exact mul_left_cancel₀ hq (congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M q j) he)

theorem MatrixTape.eta_literal_row_kernel_le_one
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) (heta:eta≠0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (G:Finset I) (hG:Module.finrank K (activeV T G)≤3) :
    Module.finrank K (etaLiteralRowKernel (activeV T G) eta)≤1 := by
  classical
  let L:=activeV T G
  let H:=etaLiteralRowKernel L eta
  let f:L→ₗ[K](WedgeCoord→K):=(columnWedge eta).comp L.subtype
  let g:H→ₗ[K]L:={
    toFun r:=⟨Matrix.vecMulVec eta r.val,r.property⟩
    map_add' a b:=by apply Subtype.ext;exact map_add (outerColumnLin eta) a.val b.val
    map_smul' c a:=by apply Subtype.ext;exact map_smul (outerColumnLin eta) c a.val }
  have hgi:Function.Injective g:=by
    intro a b he
    apply Subtype.ext
    apply outerColumnLin_injective_fin3 eta heta
    exact congrArg Subtype.val he
  have hg:g.range≤f.ker:=by
    rintro a ⟨b,rfl⟩
    exact eta_column_wedge_zero eta b.val
  have hhd:=LinearMap.finrank_range_of_inj (f:=g) hgi
  have hker:=Submodule.finrank_mono hg
  rw [hhd] at hker
  have hr:=LinearMap.finrank_range_add_finrank_ker f
  change Module.finrank K L≤3 at hG
  change Module.finrank K H≤1
  by_contra! hbad
  have hL:2≤Module.finrank K L:=by omega
  have hGne:G.Nonempty:=by
    by_contra hn
    have hg0:G=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    have hL0:L=⊥:=by
      change activeV T G=⊥
      rw [hg0];apply Submodule.span_eq_bot.mpr
      rintro x ⟨j,rfl⟩;exact (Finset.notMem_empty j.val j.property).elim
    rw [hL0,finrank_bot] at hL;omega
  obtain ⟨i,hi⟩:=hGne
  have hJ:∃ j∈G,T.V j∉K∙T.V i:=by
    by_contra! hn
    have hh:=Submodule.finrank_mono (show L≤K∙T.V i from Submodule.span_le.mpr
      (by rintro x ⟨j,rfl⟩;exact hn j.val j.property))
    rw [finrank_span_singleton (hV i)] at hh
    omega
  obtain ⟨j,hj,hj0⟩:=hJ
  have hLI:LinearIndependent K (![T.V i,T.V j]:Fin 2→Matrix (Fin 3) (Fin 3) K):=
    (LinearIndependent.pair_iff' (hV i)).mpr (fun c he=>hj0 (Submodule.mem_span_singleton.mpr ⟨c,he⟩))
  have hLI':=hgen i j hLI
  have hspan:Submodule.span K (Set.range (![columnWedge eta (T.V i),columnWedge eta (T.V j)]:Fin 2→WedgeCoord→K))≤f.range:=by
    apply Submodule.span_le.mpr
    rintro x ⟨p,rfl⟩
    fin_cases p
    · exact ⟨⟨T.V i,Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩⟩,rfl⟩
    · exact ⟨⟨T.V j,Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩
  have hh:=Submodule.finrank_mono hspan
  rw [finrank_span_eq_card hLI',Fintype.card_fin] at hh
  omega

theorem trace_outer_eta_row (B:Matrix (Fin 3) (Fin 3) K) (eta r:Fin 3→K) :
    tracePairLin B (Matrix.vecMulVec eta r)=dotProduct r (B.mulVec eta) := by
  change (∑ s:Fin 3,∑ p:Fin 3,B s p*(eta p*r s))=∑ s:Fin 3,r s*(∑ p:Fin 3,B s p*eta p)
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

#print axioms MatrixTape.eta_literal_row_kernel_le_one
#print axioms trace_outer_eta_row
end M3Foundation
