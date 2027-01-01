import H5RootWeightRigidity
import H5RootNativeProjection
import PolynomialDyadFrameOpen

/-! Four ordinary aggregates with U-span three and V-span two.
Two passive-root ordinary subtotals have rank one. Their row lines
cannot coincide, because the unique full-support U relation would
make the two root weights proportional. The two independent
rank-one V rows span the whole V bank, hence its literal column
aggregate is at most two-dimensional. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F J:Type*} [Field F] [Fintype J] [DecidableEq J]

def subtotalRow (U V:J→MatThree F) (w:J→F) (p:Fin 3×Fin 3):MatThree F:=
  ∑i,(w i*U i p.1 p.2) • V i

def subtotalRowSpace (U V:J→MatThree F) (w:J→F):Submodule F (MatThree F):=
  Submodule.span F (Set.range (subtotalRow U V w))

theorem subtotalRowSpace_le (U V:J→MatThree F) (w:J→F):
    subtotalRowSpace U V w≤Submodule.span F (Set.range V) := by
  apply Submodule.span_le.mpr
  rintro X ⟨p,rfl⟩
  exact Submodule.sum_mem _ (fun i _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

theorem subtotalRowSpace_rank (U V:J→MatThree F) (w:J→F):
    Module.finrank F (subtotalRowSpace U V w)=
      (∑i,w i • Matrix.vecMulVec (flattenThreeDyad (U i)) (flattenThreeDyad (V i))).rank := by
  let M:Matrix (Fin 3×Fin 3) (Fin 3×Fin 3) F:=∑i,w i • Matrix.vecMulVec (flattenThreeDyad (U i)) (flattenThreeDyad (V i))
  have he:M.row=(fun p=>flattenThreeDyad (subtotalRow U V w p)):=by
    funext p q
    change M p q=(∑i,(w i*U i p.1 p.2) • V i) q.1 q.2
    simp only [M,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    change (∑i,w i*(U i p.1 p.2*V i q.1 q.2))=∑i,w i*U i p.1 p.2*V i q.1 q.2
    apply Finset.sum_congr rfl
    intro i hi
    ring
  change Module.finrank F (subtotalRowSpace U V w)=M.rank
  rw [←Matrix.finrank_span_range_row,he,flattenThreeDyad_span_rank]
  rfl

theorem subtotalRowSpace_kernel_test (U V:J→MatThree F) (w:J→F) (f:MatThree F→ₗ[F]F)
    (h:subtotalRowSpace U V w≤f.ker):
    bankMap U (fun i=>w i*f (V i))=0 := by
  ext p q
  have hz:=LinearMap.mem_ker.mp (h (Submodule.subset_span ⟨(p,q),rfl⟩))
  change f (subtotalRow U V w (p,q))=0 at hz
  rw [subtotalRow,map_sum] at hz
  simp only [map_smul,smul_eq_mul] at hz
  simp only [bankMap,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  calc
    _=∑i,w i*U i p q*f (V i):=by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _=0:=hz

theorem subtotal_two_roots_columnplane
    (U V:J→MatThree F) (w1 w2 h:J→F) (r1 r2:Fin 3→F)
    (hCard:Fintype.card J=4)
    (hU:3≤Module.finrank F (Submodule.span F (Set.range U)))
    (hV:Module.finrank F (Submodule.span F (Set.range V))=2)
    (hK:(bankMap U).ker=F∙h) (hFull:∀i,h i≠0)
    (hw1:∀i,w1 i≠0) (hw2:∀i,w2 i≠0)
    (hN:¬∃c:F,∀i,w1 i=c*w2 i)
    (hR1:∀p,subtotalRow U V w1 p∈(rootRowBankLin r1).range)
    (hR2:∀p,subtotalRow U V w2 p∈(rootRowBankLin r2).range)
    (hMeet1:Module.finrank F (Submodule.span F (Set.range V)⊓(rootRowBankLin r1).range:Submodule F (MatThree F))≤1)
    (hMeet2:Module.finrank F (Submodule.span F (Set.range V)⊓(rootRowBankLin r2).range:Submodule F (MatThree F))≤1):
    ∃H:Submodule F (Fin 3→F),Module.finrank F H≤2∧∀i q,(V i).col q∈H := by
  let S:=Submodule.span F (Set.range V)
  let L1:=subtotalRowSpace U V w1
  let L2:=subtotalRowSpace U V w2
  have hL1S:L1≤S:=subtotalRowSpace_le U V w1
  have hL2S:L2≤S:=subtotalRowSpace_le U V w2
  have hL1R:L1≤(rootRowBankLin r1).range:=Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩;exact hR1 p)
  have hL2R:L2≤(rootRowBankLin r2).range:=Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩;exact hR2 p)
  have hL1le:Module.finrank F L1≤1:=(Submodule.finrank_mono (le_inf hL1S hL1R)).trans hMeet1
  have hL2le:Module.finrank F L2≤1:=(Submodule.finrank_mono (le_inf hL2S hL2R)).trans hMeet2
  have hRank(w:J→F)(hw:∀i,w i≠0):1≤Module.finrank F (subtotalRowSpace U V w):=by
    have hh:=weighted_dyad_sylvester (fun i=>flattenThreeDyad (U i)) (fun i=>flattenThreeDyad (V i)) w hw
    rw [flattenThreeDyad_span_rank,flattenThreeDyad_span_rank,hCard,←subtotalRowSpace_rank] at hh
    omega
  have hL1:Module.finrank F L1=1:=le_antisymm hL1le (hRank w1 hw1)
  have hL2:Module.finrank F L2=1:=le_antisymm hL2le (hRank w2 hw2)
  have hDist:L1≠L2:=by
    intro he
    have hSome:∃i,V i∉L1:=by
      by_contra! hAll
      have hSL:S≤L1:=Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact hAll i)
      have hh:=Submodule.finrank_mono hSL
      change Module.finrank F S=2 at hV
      omega
    obtain ⟨i,hi⟩:=hSome
    obtain ⟨f,hf,hker⟩:=Submodule.exists_le_ker_of_notMem hi
    have hker2:L2≤f.ker:=he ▸ hker
    obtain ⟨c,hc,hProp⟩:=kernel_line_forces_weight_proportional U w1 w2 (fun i=>f (V i)) h hK hFull hw1 hw2
      ⟨i,hf⟩ (subtotalRowSpace_kernel_test U V w1 f hker) (subtotalRowSpace_kernel_test U V w2 f hker2)
    exact hN ⟨c,hProp⟩
  have hN1:L1≠⊥:=by intro hz;rw [hz,finrank_bot] at hL1;omega
  have hN2:L2≠⊥:=by intro hz;rw [hz,finrank_bot] at hL2;omega
  obtain ⟨M1,hM1,hM10⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN1
  obtain ⟨M2,hM2,hM20⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN2
  have hSpan1:F∙M1=L1:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hM1)
    (by rw [finrank_span_singleton hM10,hL1])
  have hSpan2:F∙M2=L2:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hM2)
    (by rw [finrank_span_singleton hM20,hL2])
  have hInf:L1⊓L2=⊥:=by
    apply (Submodule.eq_bot_iff _).mpr
    intro M hM
    by_contra hn
    have he1:F∙M=L1:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hM.1)
      (by rw [finrank_span_singleton hn,hL1])
    have he2:F∙M=L2:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hM.2)
      (by rw [finrank_span_singleton hn,hL2])
    exact hDist (he1.symm.trans he2)
  have hSum:L1⊔L2=S:=by
    apply Submodule.eq_of_le_of_finrank_le (sup_le hL1S hL2S)
    have hh:=Submodule.finrank_sup_add_finrank_inf_eq L1 L2
    rw [hInf,finrank_bot,add_zero,hL1,hL2] at hh
    change Module.finrank F S=2 at hV
    omega
  obtain ⟨a1,ha1⟩:=hL1R hM1
  obtain ⟨a2,ha2⟩:=hL2R hM2
  let H:=Submodule.span F (Set.range (![a1,a2]:Fin 2→Fin 3→F))
  have hH:Module.finrank F H≤2:=by simpa [H,Set.finrank] using finrank_range_le_card (R:=F) (![a1,a2]:Fin 2→Fin 3→F)
  have hA1:a1∈H:=Submodule.subset_span ⟨0,rfl⟩
  have hA2:a2∈H:=Submodule.subset_span ⟨1,rfl⟩
  have hM1H:M1∈columnBank H:=by
    rw [←ha1]
    intro q
    change (Matrix.vecMulVec a1 r1).col q∈H
    have he:(Matrix.vecMulVec a1 r1).col q=r1 q • a1:=by funext p;simp [Matrix.vecMulVec_apply,Matrix.col,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ hA1
  have hM2H:M2∈columnBank H:=by
    rw [←ha2]
    intro q
    change (Matrix.vecMulVec a2 r2).col q∈H
    have he:(Matrix.vecMulVec a2 r2).col q=r2 q • a2:=by funext p;simp [Matrix.vecMulVec_apply,Matrix.col,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he]
    exact Submodule.smul_mem _ _ hA2
  have hS:S≤columnBank H:=by
    rw [←hSum,←hSpan1,←hSpan2]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hM1H) ((Submodule.span_singleton_le_iff_mem _ _).mpr hM2H)
  exact ⟨H,hH,fun i q=>hS (Submodule.subset_span ⟨i,rfl⟩) q⟩

set_option pp.fullNames true
#print axioms subtotalRowSpace_le
#print axioms subtotalRowSpace_rank
#print axioms subtotalRowSpace_kernel_test
#print axioms subtotal_two_roots_columnplane
end M3Integration
