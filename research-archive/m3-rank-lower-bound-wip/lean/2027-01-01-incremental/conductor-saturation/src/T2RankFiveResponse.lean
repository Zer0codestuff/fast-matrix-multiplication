import SecondPairRelation
import ResponseDualPair
import InactiveBetaRestriction
/-! Native t2 q5 cannot have l5 on the full rank-six mask-square locus.
Uses all-slot exact response saturation and the inactivity restriction
injectivity; no inactive count or arbitrary capacity bound. -/
open scoped BigOperators Matrix
namespace M3Foundation
open M3Conductor Module
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

noncomputable def responseRowAt (c:Fin 3→K) (p:Fin 3) : Matrix (Fin 3) (Fin 3) K→ₗ[K]K where
  toFun M:=dotProduct c (fun s=>M s p)
  map_add' A B:=by change dotProduct c ((fun s=>A s p)+(fun s=>B s p))=_;rw [dotProduct_add]
  map_smul' a M:=by change dotProduct c (a•(fun s=>M s p))=_;rw [dotProduct_smul];rfl

theorem responseRowAt_outer (c a u:Fin 3→K) (p:Fin 3) :
    responseRowAt c p (Matrix.vecMulVec a u)=dotProduct c a*u p := by
  change (∑ s,c s*(a s*u p))=(∑ s,c s*a s)*u p
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]

theorem MatrixTape.BrentExact.responseRowAt_native
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u c:Fin 3→K) (p:Fin 3)
    (B:Matrix (Fin 3) (Fin 3) K) :
    ∑ i,(T.maskLin eta u i*responseRowAt c p (T.W i))*T.beta B i=dotProduct c (B.mulVec eta)*u p := by
  have hh:=congrArg (responseRowAt c p) (h.mul_eq (Matrix.vecMulVec eta u) B)
  simp only [map_sum,map_smul] at hh
  change (∑ i,(T.maskLin eta u i*T.beta B i)*responseRowAt c p (T.W i))=
    responseRowAt c p (B*Matrix.vecMulVec eta u) at hh
  rw [Matrix.mul_vecMulVec,responseRowAt_outer] at hh
  simpa [mul_assoc,mul_left_comm,mul_comm] using hh

theorem MatrixTape.BrentExact.second_rank_five_response_not_five
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I=21) (eta:Fin 3→K) (heta:eta≠0)
    (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (hgen:MatrixPairProjectionGeneric T.V eta) (hV:∀ i,T.V i≠0)
    (ht:Module.finrank K (T.secondZ eta)=2)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=5)
    (hm2:Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=6) :
    Module.finrank K (h.secondResponseSpace eta)≤4 := by
  classical
  have hbudget:=h.secondResponse_budget eta
  rw [hI,hm2,Fintype.card_fin] at hbudget
  by_contra! hbad
  have hl:Module.finrank K (h.secondResponseSpace eta)=5:=by omega
  have hexact : Fintype.card (Fin 3)*Module.finrank K (h.secondResponseSpace eta)+
      Module.finrank K (productSpan (T.maskSpace eta) (T.maskSpace eta))=Fintype.card I := by rw [hI,hm2,hl,Fintype.card_fin]
  obtain ⟨z0,z1,hZ,hZi⟩:=exists_basisPair_of_finrank_two ht
  obtain ⟨u,v,hu,hv,hrel⟩:=h.second_rank_five_relation eta h1 hnz z0 z1 hZ hZi hq
  obtain ⟨c0,c1,hc,hann⟩:=five_response_row_pair_annihilator (h.secondResponseSpace eta) hl z0 z1 hZ
  have h_ann (i:I) (p:Fin 3) :
      z0.val i*responseRowAt c0 p (T.W i)+z1.val i*responseRowAt c1 p (T.W i)=0 := by
    have hh := hann _ (h.W_columns_in_exact_response_fibre eta hexact i p)
    change dotProduct c0 (z0.val i•(fun s=>T.W i s p))+
      dotProduct c1 (z1.val i•(fun s=>T.W i s p))=0 at hh
    rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hh
    exact hh
  let w (p:Fin 3) (i:I):K:=T.maskLin eta v i*responseRowAt c0 p (T.W i)-T.maskLin eta u i*responseRowAt c1 p (T.W i)
  have hw (p:Fin 3) (i:I) (hi:¬secondInactive T eta i):w p i=0 := by
    have hact:z0.val i≠0∨z1.val i≠0 := by
      by_contra! hz
      apply hi
      intro z
      obtain ⟨a,b,rfl⟩:=hZ z
      change a*z0.val i+b*z1.val i=0
      simp [hz.1,hz.2]
    have he:=congrFun hrel i
    change T.maskLin eta u i*z0.val i+T.maskLin eta v i*z1.val i=0 at he
    have hh:=h_ann i p
    rcases hact with ha|hb
    · apply (mul_left_cancel₀ ha)
      change z0.val i*(T.maskLin eta v i*responseRowAt c0 p (T.W i)-T.maskLin eta u i*responseRowAt c1 p (T.W i))=z0.val i*0
      linear_combination T.maskLin eta v i*hh-responseRowAt c1 p (T.W i)*he
    · apply (mul_left_cancel₀ hb)
      change z1.val i*(T.maskLin eta v i*responseRowAt c0 p (T.W i)-T.maskLin eta u i*responseRowAt c1 p (T.W i))=z1.val i*0
      linear_combination responseRowAt c0 p (T.W i)*he-T.maskLin eta u i*hh
  have hsum (p:Fin 3) (B:Matrix (Fin 3) (Fin 3) K) :
      ∑ i,w p i*T.beta B i=dotProduct c0 (B.mulVec eta)*v p-dotProduct c1 (B.mulVec eta)*u p := by
    simp only [w,sub_mul,Finset.sum_sub_distrib,h.responseRowAt_native]
  have hvanish (p:Fin 3) (B:Matrix (Fin 3) (Fin 3) K):∑ i,w p i*T.beta B i=0 :=
    h.inactive_beta_linear_combination eta heta hgen hV (by omega) (w p) (hw p) (fun C hC=>by rw [hsum,hC];simp) B
  have hCv (B:Matrix (Fin 3) (Fin 3) K):dotProduct c0 (B.mulVec eta)•v=dotProduct c1 (B.mulVec eta)•u := by
    funext p
    change dotProduct c0 (B.mulVec eta)*v p=dotProduct c1 (B.mulVec eta)*u p
    exact sub_eq_zero.mp ((hsum p B).symm.trans (hvanish p B))
  have hz0 (B:Matrix (Fin 3) (Fin 3) K):dotProduct c0 (B.mulVec eta)=0 := by
    by_contra hn
    apply hv
    refine Submodule.mem_span_singleton.mpr ⟨(dotProduct c0 (B.mulVec eta))⁻¹*dotProduct c1 (B.mulVec eta),?_⟩
    rw [← smul_smul,← hCv B,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hz1 (B:Matrix (Fin 3) (Fin 3) K):dotProduct c1 (B.mulVec eta)=0 := by
    have hh:=hCv B
    rw [hz0 B,zero_smul] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_right hu
  obtain ⟨q,hq'⟩:=M3Pointcap.exists_nonzero_coord heta
  have hprobe (s:Fin 3): (Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q (eta q)⁻¹)).mulVec eta=Pi.single s (1:K) := by
    rw [Matrix.vecMulVec_mulVec]
    simp [single_dotProduct,hq']
  have hc0:c0=0 := by
    funext s
    have hh:=hz0 (Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q (eta q)⁻¹))
    rw [hprobe,dotProduct_single_one] at hh
    exact hh
  have hc1:c1=0 := by
    funext s
    have hh:=hz1 (Matrix.vecMulVec (Pi.single s (1:K)) (Pi.single q (eta q)⁻¹))
    rw [hprobe,dotProduct_single_one] at hh
    exact hh
  exact hc.elim (fun h=>h hc0) (fun h=>h hc1)

#print axioms MatrixTape.BrentExact.second_rank_five_response_not_five
end M3Foundation
