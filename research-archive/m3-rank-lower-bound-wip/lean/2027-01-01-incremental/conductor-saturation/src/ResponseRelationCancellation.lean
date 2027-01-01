import ResponseSurplusMap
import SecondEtaKernel
import T2RankFiveResponse
/-! Native cancellation for any relation m(u)z0+m(v)z1=0, without
response saturation. The physical-row contraction of every surplus
annihilator lies in the inactive literal eta-row kernel. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Native
variable {K I Z:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
  [AddCommGroup Z] [Module K Z]

def responseRelationRow (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (u v:Fin 3→K) :
    (Fin 3→L)→ₗ[K](Fin 3→K) where
  toFun x:=∑ p:Fin 3,(v p•(x p).val.1-u p•(x p).val.2)
  map_add' x y:=by
    funext j
    simp only [Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Submodule.coe_add,Prod.fst_add,Prod.snd_add]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp;ring
  map_smul' a x:=by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp;ring

noncomputable def inactiveLabels (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) : Finset I := by
  classical
  exact Finset.univ.filter (secondInactive T eta)

noncomputable def activeLabels (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (eta:Fin 3→K) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>¬secondInactive T eta i)

theorem MatrixTape.BrentExact.response_relation_cancel
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (u v:Fin 3→K) (hrel:T.maskLin eta u*z0.val+T.maskLin eta v*z1.val=0)
    (x:Fin 3→ responseAnnSpace (h.secondResponseSpace eta) z0 z1)
    (hx:h.responseSurplusMap eta z0 z1 x=0) :
    responseRelationRow _ u v x∈etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta := by
  classical
  let L:=activeV T (inactiveLabels T eta)
  let C0 (i:I):K:=∑ p:Fin 3,dotProduct (x p).val.1 (fun s=>T.W i s p)
  let C1 (i:I):K:=∑ p:Fin 3,dotProduct (x p).val.2 (fun s=>T.W i s p)
  have hann (i:I):z0.val i*C0 i+z1.val i*C1 i=0:=by
    have hh:=congrFun hx i
    rw [h.responseSurplusMap_formula] at hh
    change (∑ p:Fin 3,(z0.val i*dotProduct (x p).val.1 (fun s=>T.W i s p)+
      z1.val i*dotProduct (x p).val.2 (fun s=>T.W i s p)))=0 at hh
    change z0.val i*(∑ p:Fin 3,dotProduct (x p).val.1 (fun s=>T.W i s p))+
      z1.val i*(∑ p:Fin 3,dotProduct (x p).val.2 (fun s=>T.W i s p))=0
    simpa only [Finset.sum_add_distrib,Finset.mul_sum] using hh
  let w (i:I):K:= T.maskLin eta v i*C0 i-T.maskLin eta u i*C1 i
  have hw (i:I) (hi:¬secondInactive T eta i):w i=0:=by
    have hact:z0.val i≠0∨z1.val i≠0:=by
      by_contra! hz
      apply hi
      intro z
      obtain ⟨a,b,rfl⟩:=hZ z
      change a*z0.val i+b*z1.val i=0
      simp [hz.1,hz.2]
    have he:=congrFun hrel i
    change T.maskLin eta u i*z0.val i+T.maskLin eta v i*z1.val i=0 at he
    have hh:=hann i
    rcases hact with ha|hb
    · apply mul_left_cancel₀ ha
      change z0.val i*(T.maskLin eta v i*C0 i-T.maskLin eta u i*C1 i)=z0.val i*0
      linear_combination T.maskLin eta v i*hh-C1 i*he
    · apply mul_left_cancel₀ hb
      change z1.val i*(T.maskLin eta v i*C0 i-T.maskLin eta u i*C1 i)=z1.val i*0
      linear_combination C0 i*he-T.maskLin eta u i*hh
  have hsumL:(∑ i,w i•T.V i)∈L:=by
    apply Submodule.sum_mem
    intro i hi
    by_cases hI:secondInactive T eta i
    · exact L.smul_mem _ (Submodule.subset_span ⟨⟨i,by unfold inactiveLabels;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI⟩⟩,rfl⟩)
    · rw [hw i hI,zero_smul];exact L.zero_mem
  have hsum (B:Matrix (Fin 3) (Fin 3) K):∑ i,w i*T.beta B i=
      dotProduct (responseRelationRow _ u v x) (B.mulVec eta) := by
    calc
      _=∑ p:Fin 3,((∑ i,(T.maskLin eta v i*responseRowAt (x p).val.1 p (T.W i))*T.beta B i)-
         (∑ i,(T.maskLin eta u i*responseRowAt (x p).val.2 p (T.W i))*T.beta B i)) := by
        change (∑ i,(T.maskLin eta v i*(∑ p:Fin 3,responseRowAt (x p).val.1 p (T.W i))-
          T.maskLin eta u i*(∑ p:Fin 3,responseRowAt (x p).val.2 p (T.W i)))*T.beta B i)=_
        have hs (r:Fin 3→K) (c:Fin 3→Fin 3→K):
            (∑ i,T.maskLin eta r i*(∑ p:Fin 3,responseRowAt (c p) p (T.W i))*T.beta B i)=
            ∑ p:Fin 3,∑ i,(T.maskLin eta r i*responseRowAt (c p) p (T.W i))*T.beta B i:=by
          simp_rw [Finset.mul_sum,Finset.sum_mul]
          exact Finset.sum_comm
        simp only [sub_mul,Finset.sum_sub_distrib]
        rw [hs v (fun p=>(x p).val.1),hs u (fun p=>(x p).val.2)]
      _=∑ p:Fin 3,(dotProduct (x p).val.1 (B.mulVec eta)*v p-dotProduct (x p).val.2 (B.mulVec eta)*u p) := by
        simp_rw [h.responseRowAt_native]
      _=dotProduct (responseRelationRow _ u v x) (B.mulVec eta):=by
        change _=dotProduct (∑ p:Fin 3,(v p•(x p).val.1-u p•(x p).val.2)) (B.mulVec eta)
        rw [sum_dotProduct]
        simp_rw [sub_dotProduct,smul_dotProduct,smul_eq_mul]
        apply Finset.sum_congr rfl
        intro p hp;ring
  have heq:Matrix.vecMulVec eta (responseRelationRow _ u v x)=∑ i,w i•T.V i := by
    apply traceDualMap_injective (K:=K)
    apply LinearMap.ext
    intro B
    change traceDualMap (Matrix.vecMulVec eta (responseRelationRow _ u v x)) B=traceDualMap (∑ i,w i•T.V i) B
    rw [map_sum]
    simp_rw [map_smul]
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    change tracePairLin (Matrix.vecMulVec eta (responseRelationRow _ u v x)) B=∑ i,w i*tracePairLin (T.V i) B
    rw [tracePairLin_symm (Matrix.vecMulVec eta (responseRelationRow _ u v x)) B,trace_outer_eta_row]
    have he (i:I):tracePairLin (T.V i) B=T.beta B i:=tracePairLin_symm _ _
    simp_rw [he]
    exact (hsum B).symm
  change Matrix.vecMulVec eta (responseRelationRow _ u v x)∈L
  rw [heq]
  exact hsumL

theorem MatrixTape.BrentExact.two_relation_rank_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (z0 z1:T.secondZ eta) (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (u0 u1 u2:Fin 3→K)
    (hrel0:T.maskLin eta u0*z0.val+T.maskLin eta u1*z1.val=0)
    (hrel1:T.maskLin eta u1*z0.val+T.maskLin eta u2*z1.val=0) :
    let L:=responseAnnSpace (h.secondResponseSpace eta) z0 z1
    let H:=etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta
    Module.finrank K (((H.mkQ.comp (responseRelationRow L u0 u1)).prod
      (H.mkQ.comp (responseRelationRow L u1 u2))).range)≤
      Module.finrank K (h.responseSurplusMap eta z0 z1).range := by
  let L:=responseAnnSpace (h.secondResponseSpace eta) z0 z1
  let H:=etaLiteralRowKernel (activeV T (inactiveLabels T eta)) eta
  let f:=h.responseSurplusMap eta z0 z1
  let g:=(H.mkQ.comp (responseRelationRow L u0 u1)).prod (H.mkQ.comp (responseRelationRow L u1 u2))
  have hk:f.ker≤g.ker:=by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · change H.mkQ (responseRelationRow L u0 u1 x)=0
      exact (Submodule.Quotient.mk_eq_zero H).mpr (h.response_relation_cancel eta z0 z1 hZ u0 u1 hrel0 x hx)
    · change H.mkQ (responseRelationRow L u1 u2 x)=0
      exact (Submodule.Quotient.mk_eq_zero H).mpr (h.response_relation_cancel eta z0 z1 hZ u1 u2 hrel1 x hx)
  have hkd:=Submodule.finrank_mono hk
  change Module.finrank K f.ker≤Module.finrank K g.ker at hkd
  have hf:=LinearMap.finrank_range_add_finrank_ker f
  have hg:=LinearMap.finrank_range_add_finrank_ker g
  change Module.finrank K f.range+Module.finrank K f.ker=Module.finrank K (Fin 3→L) at hf
  change Module.finrank K g.range+Module.finrank K g.ker=Module.finrank K (Fin 3→L) at hg
  change Module.finrank K g.range≤Module.finrank K f.range
  omega

#print axioms MatrixTape.BrentExact.response_relation_cancel
#print axioms MatrixTape.BrentExact.two_relation_rank_bound
end M3Foundation
