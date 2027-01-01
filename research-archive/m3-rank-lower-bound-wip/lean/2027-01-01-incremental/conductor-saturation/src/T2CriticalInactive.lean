import SecondEtaKernel
import TraceEvalPlaneOpen
import InactiveBetaRestriction
import ThreeConductorFibreClosure
/-! Minimal t=2 inactive labels have a literal coefficient bank of
dimension at most three and at most seven labels. The possible eta-row
kernel is either zero or contained in a single fixed row line, in which
case all inactive labels are in a physical row point (at most three). -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.small_literal_V_eta_kernel_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K) (heta:eta≠0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0) (G:Finset I)
    (hG:Module.finrank K (activeV T G)≤2) : etaLiteralRowKernel (activeV T G) eta=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro r hr
  change Matrix.vecMulVec eta r∈activeV T G at hr
  have hw:=eta_column_wedge_zero eta r
  have houter:Matrix.vecMulVec eta r=0:=by
    by_cases hne:G.Nonempty
    · obtain ⟨i,hi⟩:=hne
      have hm:T.V i∈activeV T G:=Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
      by_cases hline:∀ j∈G,T.V j∈K∙T.V i
      · have hL:activeV T G≤K∙T.V i:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;exact hline j.val j.property)
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hL hr)
        obtain ⟨B,hB,hBi⟩:=h.generic_projected_V_nonzero eta hgen i (hV i)
        have hh:=congrArg (tracePairLin B) hc
        rw [map_smul] at hh
        change c*T.beta B i=tracePairLin B (Matrix.vecMulVec eta r) at hh
        have hz:tracePairLin B (Matrix.vecMulVec eta r)=0:=by
          change (∑ s:Fin 3,∑ p:Fin 3,B s p*(eta p*r s))=0
          have he:∀ s:Fin 3,(∑ p:Fin 3,B s p*(eta p*r s))=(B.mulVec eta s)*r s:=by
            intro s;rw [Matrix.mulVec,dotProduct,Finset.sum_mul];apply Finset.sum_congr rfl;intro p hp;ring
          simp_rw [he,hB,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
        rw [hz] at hh
        rw [((mul_eq_zero.mp hh).resolve_right hBi),zero_smul] at hc
        exact hc.symm
      · push_neg at hline
        obtain ⟨j,hj,hj0⟩:=hline
        have hLI:LinearIndependent K (![T.V i,T.V j]:Fin 2→Matrix (Fin 3) (Fin 3) K):=
          (LinearIndependent.pair_iff' (hV i)).mpr (fun c he=>hj0 (Submodule.mem_span_singleton.mpr ⟨c,he⟩))
        let M:Submodule K (Matrix (Fin 3) (Fin 3) K):=K∙T.V i⊔K∙T.V j
        have hM:Module.finrank K M=2:=by
          change Module.finrank K (K∙T.V i⊔K∙T.V j:Submodule K (Matrix (Fin 3) (Fin 3) K))=2
          rw [Submodule.finrank_sup_span_singleton hj0,finrank_span_singleton (hV i)]
        have hEq:M=activeV T G:=Submodule.eq_of_le_of_finrank_le
          (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hm)
            ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩))) (by omega)
        rw [←hEq] at hr
        obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hr
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp ha
        obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hb
        have he:Matrix.vecMulVec eta r=c•T.V i+d•T.V j:=by rw [hc,hd,hab]
        rw [he,map_add,map_smul,map_smul] at hw
        have hLI':=hgen i j hLI
        have hz:=LinearIndependent.pair_iff.mp hLI' c d hw
        rw [he,hz.1,hz.2,zero_smul,zero_smul,zero_add]
    · have hGempty:G=∅:=Finset.not_nonempty_iff_eq_empty.mp hne
      have hK:activeV T G=⊥:=by rw [hGempty];apply Submodule.span_eq_bot.mpr;rintro x ⟨i,rfl⟩;exact (Finset.notMem_empty i.val i.property).elim
      rwa [hK,Submodule.mem_bot] at hr
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord heta
  funext s
  exact (mul_eq_zero.mp (congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>M p s) houter)).resolve_left hp

theorem MatrixTape.BrentExact.critical_inactive_eta_bank
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I=21)
    (eta:Fin 3→K) (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (G:Finset I) (hG:∀ i∈G,secondInactive T eta i)
    (hline:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤1→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤1)
    (hzeroEval:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range=0→
      traceAnnihilator (activeV T G)=⊥)
    (hplane:Module.finrank K (evalOn (traceAnnihilator (activeV T G)) eta).range≤2→
      ∀ x:Fin 3→K,Module.finrank K (evalOn (traceAnnihilator (activeV T G)) x).range≤2) :
    G.card≤7 ∧ Module.finrank K (etaLiteralRowKernel (activeV T G) eta)≤1 ∧
      (etaLiteralRowKernel (activeV T G) eta≠⊥→G.card≤3) := by
  classical
  let Z:=T.secondZ eta
  let K0:=activeV T G
  let X:=traceAnnihilator K0
  have hZ:Z≠⊥:=by intro he;change Module.finrank K Z=2 at ht;rw [he,finrank_bot] at ht;omega
  have hzero:∀ d∈Z,∀ i∈G,d i=0:=fun d hd i hi=>hG i hi ⟨d,hd⟩
  obtain ⟨hk,hGc⟩:=h.secondZeroSubcode_capacity hI eta heta h1 hnz Z le_rfl hZ G hzero hline hzeroEval
  change Module.finrank K Z=2 at ht
  change Module.finrank K K0+Module.finrank K Z≤5 at hk
  rw [ht] at hk hGc
  refine ⟨by omega,?_⟩
  by_cases hk2:Module.finrank K K0≤2
  · have he:=h.small_literal_V_eta_kernel_zero eta heta hgen hV G hk2
    rw [he,finrank_bot]
    exact ⟨by omega,fun he=>False.elim (he rfl)⟩
  · have hk3:Module.finrank K K0=3:=by omega
    have hb:=h.secondZeroSubcode_eval_budget eta heta h1 hnz Z le_rfl hZ G hzero
    change Module.finrank K (evalOn X eta).range+Module.finrank K K0+Module.finrank K Z+2≤9 at hb
    rw [hk3,ht] at hb
    have hX:=finrank_traceAnnihilator K0
    change Module.finrank K K0+Module.finrank K X=3*3 at hX
    rw [hk3] at hX
    change Module.finrank K (evalOn X eta).range≤2→∀ x:Fin 3→K,Module.finrank K (evalOn X x).range≤2 at hplane
    obtain ⟨H,hH,hXH⟩:=evalPlane_commonImage X (by omega) (hplane (by omega))
    have hle:X≤columnBank (Q:=Fin 3) H:=hXH
    have hh:=Submodule.finrank_mono hle
    rw [columnBank_finrank,Fintype.card_fin] at hh
    change Module.finrank K X≤3*Module.finrank K H at hh
    change Module.finrank K H≤2 at hH
    have hd:Module.finrank K H=2:=by omega
    have he:X=columnBank (Q:=Fin 3) H:=Submodule.eq_of_le_of_finrank_le hle (by rw [columnBank_finrank,Fintype.card_fin,hd];omega)
    let L:=laneAnnihilator H
    have hLd:Module.finrank K L=1:=by
      have h:=laneAnnihilator_finrank H
      rw [hd,Fintype.card_fin] at h
      change Module.finrank K L+2=3 at h
      omega
    have hRows (A:Matrix (Fin 3) (Fin 3) K) (hA:A∈K0) (q:Fin 3):(fun s=>A q s)∈L := by
      change dotLin (fun s=>A q s)∈H.dualAnnihilator
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      have hB:Matrix.vecMulVec v (Pi.single q (1:K))∈X:=by
        rw [he];intro p
        change (fun s=>v s*(Pi.single q (1:K):Fin 3→K) p)∈H
        have hEq:(fun s=>v s*(Pi.single q (1:K):Fin 3→K) p)=((Pi.single q (1:K):Fin 3→K) p)•v:=by
          funext s;simp [Pi.smul_apply,smul_eq_mul,mul_comm]
        rw [hEq];exact H.smul_mem _ hv
      have hh:tracePairLin A (Matrix.vecMulVec v (Pi.single q (1:K)))=0:=(mem_traceAnnihilator_iff K0 _).mp hB A hA
      change (∑ p:Fin 3,∑ s:Fin 3,A p s*(v s*(Pi.single q (1:K):Fin 3→K) p))=0 at hh
      simp [Pi.single_apply,Finset.sum_ite,mul_ite] at hh
      exact hh
    have hker:etaLiteralRowKernel K0 eta≤L := by
      intro r hr
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord heta
      have hh:=hRows (Matrix.vecMulVec eta r) hr q
      change eta q•r∈L at hh
      exact (Submodule.smul_mem_iff _ hq).mp hh
    have hG3:G.card≤3:=by
      have hL0:L≠⊥:=by intro hz;rw [hz,finrank_bot] at hLd;omega
      obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hL0
      have heq:K∙a=L:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) (by rw [finrank_span_singleton ha0,hLd])
      apply M3Native.strong_point3 h.reverse.rotate (by omega) a ha0 G
      intro i hi q
      have hh:=hRows (T.V i) (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩) q
      rw [←heq] at hh
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
      exact ⟨c,fun s=>by change T.V i q s=c*a s;exact (congrFun hc s).symm⟩
    have hdim:=Submodule.finrank_mono hker
    rw [hLd] at hdim
    exact ⟨hdim,fun _=>hG3⟩

#print axioms MatrixTape.BrentExact.small_literal_V_eta_kernel_zero
#print axioms MatrixTape.BrentExact.critical_inactive_eta_bank
end M3Foundation
