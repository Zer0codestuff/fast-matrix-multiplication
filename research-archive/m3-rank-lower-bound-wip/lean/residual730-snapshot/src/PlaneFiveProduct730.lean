import PlaneFiveNormalize730
/-! Native paired exterior products: two omitted solo outputs
account for at most two physical dimensions, so the common
thirteen-coordinate product spans all seven remaining output lanes
and the six-dimensional literal relation kernel. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem weighted_map_le_product730 {I:Type*} (D E:Submodule K (I→K))
    (u:I→K) (hu:u∈E):D.map (weightMap u)≤D*E:=by
  rintro z ⟨v,hv,rfl⟩
  have he:weightMap u v=v*u:=by funext i;exact mul_comm _ _
  rw [he]
  exact Submodule.mul_mem_mul hv hu

theorem native_common_product730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (G:Finset (Fin 21)) (hG:G.card=13) (i0 i1:Fin 21)
    (q r:(Fin 3→K)) (hqr:dotProduct r q=1)
    (D E:Submodule K ({i // i∈G}→K))
    (hA:∀p:(Fin 3→K),(fun i:{j // j∈G}=>T.alpha (Matrix.vecMulVec q p) i)∈E)
    (hB:∀t:(Fin 3→K),(fun i:{j // j∈G}=>T.beta (Matrix.vecMulVec t r) i)∈D)
    (hkill:∀p t:(Fin 3→K),∀i∉G,i≠i0→i≠i1→
      T.alpha (Matrix.vecMulVec q p) i*T.beta (Matrix.vecMulVec t r) i=0)
    (hR:Module.finrank K (exteriorRelations T.rotate.rotate G)=6)
    (hrel:exteriorRelations T.rotate.rotate G≤D*E):
    D*E=⊤:=by
  classical
  let f:({i // i∈G}→K)→ₗ[K] Mat3 (K:=K):=bankMap (fun j:{i // i∈G}=>T.W j.val)
  let P:=D*E
  let R:=P.map f
  let J:=K∙T.W i0⊔K∙T.W i1
  have hspan:R⊔J=⊤:=by
    apply top_unique
    intro M hM
    have hdyad (t p:(Fin 3→K)):Matrix.vecMulVec t p∈R⊔J:=by
      let z:{i // i∈G}→K:=fun j=>T.alpha (Matrix.vecMulVec q p) j*T.beta (Matrix.vecMulVec t r) j
      have hz:z∈P:=by
        have hh:=Submodule.mul_mem_mul (hB t) (hA p)
        have he:(fun i:{j // j∈G}=>T.beta (Matrix.vecMulVec t r) i)*(fun i:{j // j∈G}=>T.alpha (Matrix.vecMulVec q p) i)=z:=by
          funext i
          exact mul_comm _ _
        rwa [he] at hh
      have hRmem:f z∈R:=⟨z,hz,rfl⟩
      have hNative:=h.mul_eq (Matrix.vecMulVec q p) (Matrix.vecMulVec t r)
      rw [Matrix.vecMulVec_mul_vecMulVec,hqr,one_smul] at hNative
      let coeff:Fin 21→K:=fun i=>T.alpha (Matrix.vecMulVec q p) i*T.beta (Matrix.vecMulVec t r) i
      have hsum:∑i∈G,coeff i•T.W i=f z:=by
        rw [Finset.sum_subtype G (fun _=>Iff.rfl)]
        rfl
      have hfullsum:(∑i,coeff i•T.W i)=Matrix.vecMulVec t p:=hNative
      rw [←hfullsum,←Finset.sum_sdiff (Finset.subset_univ G),hsum]
      apply Submodule.add_mem
      · apply (show J≤R⊔J from le_sup_right)
        apply Submodule.sum_mem
        intro i hi
        by_cases he:i=i0
        · subst i
          exact (show K∙T.W i0≤J from le_sup_left) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        by_cases he':i=i1
        · subst i
          exact (show K∙T.W i1≤J from le_sup_right) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
        have hh:=hkill p t i (Finset.mem_sdiff.mp hi).2 he he'
        rw [show coeff i=0 from hh,zero_smul]
        exact Submodule.zero_mem _
      · exact (show R≤R⊔J from le_sup_left) hRmem
    have he:M=∑i:Fin 3,Matrix.vecMulVec (Pi.single i (1:K)) (fun j=>M i j):=by
      ext i j
      simp [Matrix.vecMulVec_apply,Pi.single_apply,ite_mul]
    rw [he]
    exact Submodule.sum_mem _ (fun i hi=>hdyad _ _)
  have hJ:Module.finrank K J≤2:=by
    have he:=Submodule.finrank_sup_add_finrank_inf_eq (K∙T.W i0) (K∙T.W i1)
    have hsingle (M:Mat3 (K:=K)):Module.finrank K (K∙M)≤1:=by
      by_cases hz:M=0
      · have hb:(K∙M:Submodule K (Mat3 (K:=K)))=⊥:=by
          apply le_antisymm _ bot_le
          exact (Submodule.span_singleton_le_iff_mem _ _).mpr (by simpa using hz)
        rw [hb,finrank_bot]
        decide
      · rw [finrank_span_singleton hz]
    have h0:=hsingle (T.W i0)
    have h1:=hsingle (T.W i1)
    change Module.finrank K J+Module.finrank K ↥((K∙T.W i0:Submodule K (Mat3 (K:=K)))⊓K∙T.W i1)=
      Module.finrank K ↥(K∙T.W i0:Submodule K (Mat3 (K:=K)))+Module.finrank K ↥(K∙T.W i1:Submodule K (Mat3 (K:=K))) at he
    exact (Nat.le_of_add_right_le (show Module.finrank K J+Module.finrank K ↥((K∙T.W i0:Submodule K (Mat3 (K:=K)))⊓K∙T.W i1)≤2 by rw [he];exact Nat.add_le_add h0 h1))
  have hdim:Module.finrank K R≥7:=by
    have he:=Submodule.finrank_sup_add_finrank_inf_eq R J
    rw [hspan,finrank_top,Module.finrank_matrix,Module.finrank_self,Fintype.card_fin] at he
    have hb:9≤Module.finrank K R+2:=calc
      9 ≤ 9+Module.finrank K ↥(R⊓J):=Nat.le_add_right _ _
      _ = Module.finrank K R+Module.finrank K J:=by exact he
      _ ≤ Module.finrank K R+2:=Nat.add_le_add_left hJ _
    omega
  let g:=f.domRestrict P
  have hg:g.range=R:=by
    ext x
    constructor
    · rintro ⟨v,rfl⟩;exact ⟨v.val,v.property,rfl⟩
    · rintro ⟨v,hv,rfl⟩;exact ⟨⟨v,hv⟩,rfl⟩
  have hker:g.ker.map P.subtype=exteriorRelations T.rotate.rotate G:=by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact LinearMap.mem_ker.mp hv
    · intro hx
      exact ⟨⟨x,hrel hx⟩,hx,rfl⟩
  have hk:= (Submodule.equivMapOfInjective P.subtype Subtype.val_injective g.ker).finrank_eq
  rw [hker,hR] at hk
  have he:=LinearMap.finrank_range_add_finrank_ker g
  rw [hg,hk] at he
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG]
  change Module.finrank K P=13
  have hcap:=Submodule.finrank_le P
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,hG] at hcap
  omega

#print axioms weighted_map_le_product730
#print axioms native_common_product730
end M3Low223
