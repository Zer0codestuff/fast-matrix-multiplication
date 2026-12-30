import NormalTripleStationaryLow
import NormalStationaryGroupDimension
/-! Exact saving-group geometry modulo the three normal matrices;
literal banks are recovered either by independence or by one genuine
held-pair exchange, never by assuming full native support. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor M3Native M3Pointcap
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

def stationaryRowBank (r:Fin 3→K):Submodule K (Matrix (Fin 3) (Fin 3) K):=
  rowOnlyBank (P:=Fin 3) (K∙r)

theorem stationaryRowBank_dim (r:Fin 3→K) (hr:r≠0) :
    Module.finrank K (stationaryRowBank r)=3:=by
  rw [stationaryRowBank,rowOnlyBank_finrank,finrank_span_singleton hr,Fintype.card_fin,mul_one]

theorem stationary_rowbank_le_normal_active
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (G:Finset I) (a r:Fin 3→K) (ha:a≠0)
    (hG:∀ i∉G,T.gamma (Matrix.vecMulVec a r) i=0) :
    stationaryRowBank r≤N⊔activeV T G := by
  classical
  obtain ⟨p,hp⟩:=exists_nonzero_coord ha
  have houter (x:Fin 3→K):Matrix.vecMulVec x r∈N⊔activeV T G:=by
    have hh:=h.normal_outer_rowbank_le G (Matrix.vecMulVec a r) hG p ((a p)⁻¹ • x)
    convert hh using 1
    ext q s
    simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    field_simp [hp]
  intro V hV
  have hsum:V=∑ p:Fin 3,Matrix.vecMulVec (Pi.single p 1) (fun s=>V p s):=by
    ext p q
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.single_apply,ite_mul]
  rw [hsum]
  apply Submodule.sum_mem
  intro p hp
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hV p)
  change c • r=(fun s=>V p s) at hc
  rw [← hc]
  have hh:=houter (c • Pi.single p 1)
  convert hh using 1
  ext i j
  simp [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm,mul_assoc]

theorem normal_stationary_rowbank_saving
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N)) (hN:Module.finrank K N=3)
    (hrect:∀ r:Fin 3→K,r≠0→N≠stationaryRowBank r)
    (G:Finset I) (hG2:G.card≤2)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0)
    (hG:∀ i∉G,T.gamma (Matrix.vecMulVec a r) i=0) :
    1≤Module.finrank K ↥(N⊓stationaryRowBank r)∧
    Module.finrank K ↥(N⊓stationaryRowBank r)≤2∧
    (Module.finrank K ↥(N⊓stationaryRowBank r)=1→
      G.card=2∧∀ i∈G,T.V i∈N⊔stationaryRowBank r) := by
  let R:=stationaryRowBank r
  let V:=activeV T G
  let k:=Module.finrank K ↥(N⊓R)
  have hR:Module.finrank K R=3:=stationaryRowBank_dim r hr
  have hle:R≤N⊔V:=stationary_rowbank_le_normal_active h G a r ha hG
  have hsup:N⊔R≤N⊔V:=sup_le le_sup_left hle
  have hsupdim:=Submodule.finrank_mono hsup
  have hdR:=Submodule.finrank_sup_add_finrank_inf_eq N R
  rw [hN,hR] at hdR
  change _+k=6 at hdR
  have hdV:=Submodule.finrank_sup_add_finrank_inf_eq N V
  rw [hN] at hdV
  have hV:Module.finrank K V≤G.card:=by
    have hh := finrank_range_le_card (R:=K) (fun i:↥G=>T.V i.val)
    change Module.finrank K V≤Fintype.card ↥G at hh
    simpa using hh
  have hk:k≤3:=by
    have hh:=Submodule.finrank_mono (inf_le_right : N⊓R≤R)
    rw [hR] at hh
    exact hh
  have hk2:k≤2:=by
    by_contra! hK
    have he:N⊓R=N:=by
      apply Submodule.eq_of_le_of_finrank_le inf_le_left
      rw [hN]
      change 3≤k
      omega
    have hn:N≤R:=by rw [← he]; exact inf_le_right
    have hh:N=R:=Submodule.eq_of_le_of_finrank_le hn (by rw [hN,hR])
    exact hrect r hr hh
  change 1≤k ∧ k≤2 ∧ (k=1→G.card=2∧∀ i∈G,T.V i∈N⊔R)
  refine ⟨by omega,hk2,?_⟩
  intro hk1
  have hg:G.card=2:=by omega
  have he:N⊔R=N⊔V:=by
    apply Submodule.eq_of_le_of_finrank_le hsup
    omega
  exact ⟨hg,fun i hi=>by rw [he]; exact (le_sup_right : V≤N⊔V) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)⟩

theorem normal_stationary_independent_literals
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (G:Finset I) (a r:Fin 3→K)
    (hG:∀ i∉G,T.gamma (Matrix.vecMulVec a r) i=0)
    (hactive:∀ i∈G,T.gamma (Matrix.vecMulVec a r) i≠0)
    (hli:LinearIndependent K (fun i:↥G=>T.U i.val)) :
    ∀ i∈G,T.V i∈N⊔stationaryRowBank r := by
  classical
  intro i hi
  apply normalTests_detect
  intro B hB
  have hBN:B∈normalTests N:=(mem_normalTests N B).mpr (fun C hC=>(mem_normalTests _ B).mp hB C ((le_sup_left : N≤N⊔stationaryRowBank r) hC))
  have hrB:Matrix.vecMul r B=0:=by
    funext q
    have hh:Matrix.vecMulVec (Pi.single q 1) r∈stationaryRowBank r:=by
      intro p
      change (Pi.single q (1:K) : Fin 3→K) p • r∈K∙r
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hz:traceLinearMap B (Matrix.vecMulVec (Pi.single q 1) r)=0:=
      (mem_normalTests _ B).mp hB _ ((le_sup_right : stationaryRowBank r≤N⊔stationaryRowBank r) hh)
    rw [trace_outer_normal,Matrix.dotProduct_mulVec,dotProduct_single,mul_one] at hz
    exact hz
  have hh:=h.2 (Matrix.vecMulVec a r) B hBN
  rw [Matrix.vecMulVec_mul,hrB,Matrix.vecMulVec_zero] at hh
  have hsum : (∑ j:↥G,(T.gamma (Matrix.vecMulVec a r) j.val*T.beta B j.val) • T.U j.val)=0:=by
    rw [← Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.gamma (Matrix.vecMulVec a r) i*T.beta B i) • T.U i),← hh]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hnot
    simp [hG j hnot]
  have he:=Fintype.linearIndependent_iff.mp hli _ hsum (⟨i,hi⟩:↥G)
  exact (mul_eq_zero.mp he).resolve_left (hactive i hi)

theorem normal_stationary_proportional_aggregate
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {N:Submodule K (Matrix (Fin 3) (Fin 3) K)}
    (h:T.RestrictedExact (normalTests N))
    (G:Finset I) (a r:Fin 3→K)
    (hG:∀ i∉G,T.gamma (Matrix.vecMulVec a r) i=0)
    (U:Matrix (Fin 3) (Fin 3) K) (hU:U≠0)
    (c:↥G→K) (hc:∀ i:↥G,T.U i.val=c i • U) :
    (∑ i:↥G,(T.gamma (Matrix.vecMulVec a r) i.val*c i) • T.V i.val)∈N⊔stationaryRowBank r := by
  classical
  apply normalTests_detect
  intro B hB
  have hBN:B∈normalTests N:=(mem_normalTests N B).mpr (fun C hC=>(mem_normalTests _ B).mp hB C ((le_sup_left : N≤N⊔stationaryRowBank r) hC))
  have hrB:Matrix.vecMul r B=0:=by
    funext q
    have hh:Matrix.vecMulVec (Pi.single q 1) r∈stationaryRowBank r:=by
      intro p
      change (Pi.single q (1:K) : Fin 3→K) p • r∈K∙r
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hz:traceLinearMap B (Matrix.vecMulVec (Pi.single q 1) r)=0:=
      (mem_normalTests _ B).mp hB _ ((le_sup_right : stationaryRowBank r≤N⊔stationaryRowBank r) hh)
    rw [trace_outer_normal,Matrix.dotProduct_mulVec,dotProduct_single,mul_one] at hz
    exact hz
  have hh:=h.2 (Matrix.vecMulVec a r) B hBN
  rw [Matrix.vecMulVec_mul,hrB,Matrix.vecMulVec_zero] at hh
  have hsum : (∑ j:↥G,(T.gamma (Matrix.vecMulVec a r) j.val*T.beta B j.val) • T.U j.val)=0:=by
    rw [← Finset.sum_subtype G (fun _=>Iff.rfl) (fun i:I=>(T.gamma (Matrix.vecMulVec a r) i*T.beta B i) • T.U i),← hh]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hnot
    simp [hG j hnot]
  simp_rw [hc,smul_smul,← Finset.sum_smul] at hsum
  have hz: (∑ i:↥G,T.gamma (Matrix.vecMulVec a r) i.val*T.beta B i.val*c i)=0:=
    (smul_eq_zero.mp hsum).resolve_right hU
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  calc
    _=(∑ i:↥G,T.gamma (Matrix.vecMulVec a r) i.val*T.beta B i.val*c i):=by
      apply Finset.sum_congr rfl
      intro i hi
      change T.gamma (Matrix.vecMulVec a r) i.val*c i*T.beta B i.val=_
      ring
    _=0:=hz

#print axioms normal_stationary_rowbank_saving
#print axioms normal_stationary_independent_literals
#print axioms normal_stationary_proportional_aggregate
end M3Foundation
