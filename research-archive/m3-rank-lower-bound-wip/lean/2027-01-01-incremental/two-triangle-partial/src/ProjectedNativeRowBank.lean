import DualMatroidClassTerminal
import RankOneSupportSix
import CNoConicProof07

/-! After one U projection preserving the native test space, the
untouched second factors contain the *whole* literal native rowbank.
Therefore all remaining exterior directions are bounded by the
surplus over its physical dimension. This replaces a second graph
deletion without changing the rank argument. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem dyad_mem_rowBank (a r:Vec3 K):dyad a r∈rowOnlyBank (P:=Fin 3) (K∙r):=by
  intro j
  refine Submodule.mem_span_singleton.mpr ⟨a j,?_⟩
  funext k
  simp [dyad,Matrix.vecMulVec_apply,Matrix.transpose_apply,Matrix.col,smul_eq_mul,Pi.smul_apply]

theorem projected_native_rowbank_contained {T:TTape} (h:T.BrentExact)
    (E:Submodule K (Mat3 K)) (G Z:Finset I) (hE:supported T G E)
    (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K))
    (hR:∀r∈R,dyad a r∈E)
    (F:Mat3 K→ₗ[K]Mat3 K) (hfix:∀C∈E,∀B:Mat3 K,F (C*B)=C*B)
    (hkill:∀i∈Z,F (T.U i)=0):
    rowOnlyBank (P:=Fin 3) R≤labelSpan (K:=K) T.V (G\Z):=by
  classical
  obtain ⟨T',h',hE',hV⟩:=M3NoConic.general_U_graph_deletion h E G Z hE F hfix hkill
  let G':=(G\Z).map (Function.Embedding.inl : I↪Sum I (Fin 3×Fin 3×Fin 3))
  have hspan:activeV T' G'≤labelSpan (K:=K) T.V (G\Z):=by
    apply Submodule.span_le.mpr
    rintro M ⟨i,rfl⟩
    obtain ⟨j,hj,hEq⟩:=Finset.mem_map.mp i.property
    change T'.V i.val∈_
    rw [←hEq]
    change T'.V (Sum.inl j)∈_
    rw [hV j (Finset.mem_sdiff.mp hj).2]
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  have hrow:R≤rowAggregate E:=by
    obtain ⟨j,hj⟩:=Function.ne_iff.mp ha
    intro r hr
    have hex:a j • r∈rowAggregate E:=by
      apply Submodule.subset_span
      refine ⟨(dyad a r).transpose,⟨dyad a r,hR r hr,rfl⟩,j,?_⟩
      funext k
      simp [dyad,Matrix.vecMulVec_apply,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul]
    have he:=Submodule.smul_mem (rowAggregate E) (a j)⁻¹ hex
    rwa [smul_smul,inv_mul_cancel₀ hj,one_smul] at he
  have hnative:=M3NoConic.rowOnlyBank_le_activeV h' G' E hE'
  apply le_trans _ (hnative.trans hspan)
  intro M hM j
  exact hrow (hM j)

theorem projected_native_exterior_rank_budget {T:TTape} (h:T.BrentExact)
    (E:Submodule K (Mat3 K)) (G Z:Finset I) (hE:supported T G E)
    (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K))
    (hR:∀r∈R,dyad a r∈E)
    (F:Mat3 K→ₗ[K]Mat3 K) (hfix:∀C∈E,∀B:Mat3 K,F (C*B)=C*B)
    (hkill:∀i∈Z,F (T.U i)=0):
    Module.finrank K (labelSpan (K:=K) (fun i=>(rowOnlyBank (P:=Fin 3) R).mkQ (T.V i)) (G\Z))+
      3*Module.finrank K R≤(G\Z).card:=by
  classical
  let S:=labelSpan (K:=K) T.V (G\Z)
  let H:=rowOnlyBank (P:=Fin 3) R
  have hH:H≤S:=projected_native_rowbank_contained h E G Z hE a ha R hR F hfix hkill
  let g:=H.mkQ.comp S.subtype
  have hg:g.range=labelSpan (K:=K) (fun i=>H.mkQ (T.V i)) (G\Z):=by
    rw [LinearMap.range_comp,Submodule.range_subtype,show S=labelSpan (K:=K) T.V (G\Z) from rfl,
      labelSpan,Submodule.map_span]
    congr 1
    ext x;constructor
    · rintro ⟨M,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨T.V i,⟨i,rfl⟩,rfl⟩
  have hk:Module.finrank K H≤Module.finrank K g.ker:=by
    let L:H→ₗ[K]S:=Submodule.inclusion hH
    have hL:Function.Injective L:=Submodule.inclusion_injective hH
    have hle:H.map (LinearMap.id : Mat3 K→ₗ[K]Mat3 K)≤H:=by simp
    let L':H→ₗ[K]g.ker:=L.codRestrict g.ker (by
      intro x;apply LinearMap.mem_ker.mpr
      change H.mkQ x.val=0
      exact (Submodule.Quotient.mk_eq_zero H).mpr x.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=L') (by
      intro x y he;apply hL;exact congrArg Subtype.val he)
  have hr:=LinearMap.finrank_range_add_finrank_ker g
  rw [hg] at hr
  have hs:=LinearMap.finrank_range_le (restrictedBankMap (K:=K) T.V (G\Z))
  have he:(restrictedBankMap (K:=K) T.V (G\Z)).range=S:=by
    unfold restrictedBankMap S labelSpan
    rw [bankMap_range]
  rw [he,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hs
  change Module.finrank K S≤(G\Z).card at hs
  have hdim:Module.finrank K H=3*Module.finrank K R:=by simp [H,rowOnlyBank_finrank]
  rw [hdim] at hk
  change Module.finrank K (labelSpan (K:=K) (fun i=>H.mkQ (T.V i)) (G\Z))+3*Module.finrank K R≤(G\Z).card
  omega

#print axioms projected_native_rowbank_contained
#print axioms projected_native_exterior_rank_budget
end M3TwoTriangle
