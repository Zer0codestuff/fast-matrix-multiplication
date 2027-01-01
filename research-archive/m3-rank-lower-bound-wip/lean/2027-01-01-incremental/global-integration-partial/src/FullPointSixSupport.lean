import FullPointSixFrame
import FullPointFiveCapacity

/-! Any subset of the native outer frame needs three retained
labels per independent dual row. A repeated output ray consequently
gives six labels plus the removed graph pivot in a fullpoint4 bank. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Native M3PlaneFilter M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def outerFrameTest (u r:Fin 3→Fin 3→K) (j:Fin 3):FullPointMat K:=Matrix.vecMulVec (u j) (r j)

def outerFrameSupport (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (G:Finset I) (u r:Fin 3→Fin 3→K) (J:Finset (Fin 3)) : Finset I :=
  G.filter (fun i=>∃ j∈J,T.beta (outerFrameTest u r j) i≠0)

theorem outerFrameSupport_lower
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (G:Finset I) (u r:Fin 3→Fin 3→K) (J:Finset (Fin 3))
    (hu:∀ j,u j≠0) (hr:LinearIndependent K r)
    (hG:∀ j∈J,∀ i∉G,T.beta (outerFrameTest u r j) i=0) :
    3*J.card≤(outerFrameSupport T G u r J).card := by
  let E:=Submodule.span K (Set.range fun j:↥J=>outerFrameTest u r j.val)
  have he:supported T.rotate.rotate (outerFrameSupport T G u r J) E:=by
    intro B hB i hi
    have hh:E≤((LinearMap.proj i).comp T.betaLin).ker:=by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      apply LinearMap.mem_ker.mpr
      change T.beta (outerFrameTest u r j.val) i=0
      by_cases hg:i∈G
      · by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨hg,j.val,j.property,hn⟩)
      · exact hG j.val j.property i hg
    exact LinearMap.mem_ker.mp (hh hB)
  have hrow:=Submodule.finrank_mono (outer_subset_rowAggregate u r hu J)
  have hli:LinearIndependent K (fun j:↥J=>r j.val):=hr.comp _ Subtype.val_injective
  rw [finrank_span_eq_card hli,Fintype.card_coe] at hrow
  change J.card≤Module.finrank K (rowAggregate E) at hrow
  have hh:=row_mass_to_V h.rotate.rotate _ E he
  rw [Fintype.card_fin] at hh
  have hc:Module.finrank K (activeV T.rotate.rotate (outerFrameSupport T G u r J))≤(outerFrameSupport T G u r J).card:=by
    rw [←Fintype.card_coe]
    exact finrank_range_le_card (R:=K) (fun i:↥(outerFrameSupport T G u r J)=>T.rotate.rotate.V i)
  omega

theorem outer_projection_active_column
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (G:Finset I) (E:Submodule K (FullPointMat K)) (hE:supported T.rotate.rotate G E)
    (hG:G.card=Fintype.card (Fin 3)*Fintype.card (Fin 3))
    (hU:Module.finrank K (activeU T G)=G.card)
    (u r:Fin 3→K) (hB:Matrix.vecMulVec u r∈E) (i:↥G)
    (hi:T.beta (Matrix.vecMulVec u r) i≠0) :
    T.W i∈columnBank (K∙u) := by
  have hh:=alphaDualBasis_beta_slice T h G E hE hG hU _ hB i
  have hbank:(Matrix.vecMulVec u r)*(alphaDualBasis T G hG hU i)∈columnBank (K∙u):=by
    rw [Matrix.vecMulVec_mul]
    intro p
    have hcol:(fun q=>(Matrix.vecMulVec u (r ᵥ* alphaDualBasis T G hG hU i)) q p)=
        (r ᵥ* alphaDualBasis T G hG hU i) p • u:=by
      funext q
      simp [Matrix.vecMulVec_apply,mul_comm]
    rw [hcol]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  rw [hh] at hbank
  have hx:=(columnBank (Q:=Fin 3) (K∙u)).smul_mem (T.beta (Matrix.vecMulVec u r) i)⁻¹ hbank
  rwa [smul_smul,inv_mul_cancel₀ hi,one_smul] at hx

theorem common_col_banks_inter_zero
    (u v:Fin 3→K) (hu:u≠0) (hv:v≠0) (hneq:K∙u≠K∙v)
    (W:FullPointMat K) (hU:W∈columnBank (K∙u)) (hV:W∈columnBank (K∙v)) : W=0 := by
  ext p q
  have he:(K∙u :Submodule K (Fin 3→K))⊓K∙v=⊥:=by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    by_contra hn
    have ha:K∙x≤K∙u:=(Submodule.span_singleton_le_iff_mem _ _).mpr hx.1
    have hb:K∙x≤K∙v:=(Submodule.span_singleton_le_iff_mem _ _).mpr hx.2
    have h1:=Submodule.eq_of_le_of_finrank_le ha (by rw [finrank_span_singleton hu,finrank_span_singleton hn])
    have h2:=Submodule.eq_of_le_of_finrank_le hb (by rw [finrank_span_singleton hv,finrank_span_singleton hn])
    exact hneq (h1.symm.trans h2)
  have hh:(fun k=>W k q)∈(K∙u :Submodule K (Fin 3→K))⊓K∙v:=⟨hU q,hV q⟩
  rw [he,Submodule.mem_bot] at hh
  exact congrFun hh p

theorem graph_pivot_common_col_capacity
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (u:Fin 3→K) (hu:u≠0) (d:I) (S:Finset I) (hd:d∉S)
    (lambda:I→K) (hS:∀ i∈S,T.W i-lambda i • T.W d∈columnBank (K∙u)) :
    S.card≤5 := by
  let H:=rowOnlyBank (P:=Fin 3) (K∙u)
  let M:=H⊔K∙(T.W d).transpose
  have hH:Module.finrank K H=3:=by rw [rowOnlyBank_finrank,Fintype.card_fin,finrank_span_singleton hu,mul_one]
  have hM:Module.finrank K M≤4:=by
    have hh:=Submodule.finrank_add_le_finrank_add_finrank H (K∙(T.W d).transpose)
    have h1:Module.finrank K (K∙(T.W d).transpose)≤1:=by
      by_cases hz:(T.W d).transpose=0
      · rw [hz,Submodule.span_zero_singleton,finrank_bot]
        omega
      · rw [finrank_span_singleton hz]
    change Module.finrank K M≤Module.finrank K H+Module.finrank K (K∙(T.W d).transpose) at hh
    omega
  have hcap:=exact_weak_fullrow_four h.reverse.rotate.rotate hi
  have hL:∀ i∈insert d S,T.reverse.rotate.rotate.V i∈M := by
    intro i hi
    change (T.W i).transpose∈M
    rcases Finset.mem_insert.mp hi with rfl|hs
    · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    · apply Submodule.mem_sup.mpr
      refine ⟨(T.W i-lambda i • T.W d).transpose,?_,lambda i • (T.W d).transpose,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),?_⟩
      · intro p
        exact hS i hs p
      · rw [Matrix.transpose_sub,Matrix.transpose_smul,sub_add_cancel]
  have hh:=hcap u hu M le_sup_left hM (insert d S) hL
  rw [Finset.card_insert_of_notMem hd] at hh
  omega

set_option pp.fullNames true
#print axioms outerFrameSupport_lower
#print axioms outer_projection_active_column
#print axioms common_col_banks_inter_zero
#print axioms graph_pivot_common_col_capacity
end M3Integration
