import PartialPairPhysical
/-! Dimension of compatible native row pairs after imposing reciprocity.
This is the common partial-conductor rank reduction for t3 d=0/1 and t2
stationary, independent of the second word dimension. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

def rowPairDifference (A0 A1:(Fin 3→K)→ₗ[K]Y) : ((Fin 3→K)×(Fin 3→K))→ₗ[K]Y :=
  A1.comp (LinearMap.fst K _ _)-A0.comp (LinearMap.snd K _ _)

def rowPairKernel (A0 A1:(Fin 3→K)→ₗ[K]Y) : Submodule K ((Fin 3→K)×(Fin 3→K)) :=
  (rowPairDifference A0 A1).ker

theorem rowPairDifference_range (A0 A1:(Fin 3→K)→ₗ[K]Y) :
    (rowPairDifference A0 A1).range=A0.range⊔A1.range := by
  apply le_antisymm
  · rintro w ⟨⟨a,b⟩,rfl⟩
    have ha : A1 a∈A1.range:=⟨a,rfl⟩
    have hb : A0 b∈A0.range:=⟨b,rfl⟩
    exact Submodule.sub_mem _ ((show A1.range≤A0.range⊔A1.range from le_sup_right) ha) ((show A0.range≤A0.range⊔A1.range from le_sup_left) hb)
  · apply sup_le
    · rintro w ⟨b,rfl⟩
      refine ⟨(0,-b),?_⟩
      change A1 0-A0 (-b)=A0 b
      simp
    · rintro w ⟨a,rfl⟩
      refine ⟨(a,0),?_⟩
      change A1 a-A0 0=A1 a
      simp

theorem rowPair_kernel_rank (A0 A1:(Fin 3→K)→ₗ[K]Y) :
    Module.finrank K (A0.range⊔A1.range : Submodule K Y)+Module.finrank K (rowPairKernel A0 A1)=6 := by
  have hh:=LinearMap.finrank_range_add_finrank_ker (rowPairDifference A0 A1)
  rw [rowPairDifference_range] at hh
  simp only [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  change Module.finrank K (A0.range⊔A1.range : Submodule K Y)+Module.finrank K (rowPairDifference A0 A1).ker=6
  omega

def rowPairAggregate (L:Submodule K ((Fin 3→K)×(Fin 3→K))) : Submodule K (Fin 3→K) :=
  L.map (LinearMap.fst K _ _)⊔L.map (LinearMap.snd K _ _)

theorem rowPair_first_mem (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (x:(Fin 3→K)×(Fin 3→K)) (hx:x∈L) : x.1∈rowPairAggregate L :=
  (show L.map (LinearMap.fst K _ _)≤rowPairAggregate L from le_sup_left) ⟨x,hx,rfl⟩

theorem rowPair_second_mem (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (x:(Fin 3→K)×(Fin 3→K)) (hx:x∈L) : x.2∈rowPairAggregate L :=
  (show L.map (LinearMap.snd K _ _)≤rowPairAggregate L from le_sup_right) ⟨x,hx,rfl⟩

noncomputable def rowRecip (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (u v:Fin 3→K) :
    (Fin 3→L)→ₗ[K](Fin 3→K) where
  toFun x:=∑ p,(v p•(x p).val.1-u p•(x p).val.2)
  map_add' x y:=by
    funext s
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Submodule.coe_add,Prod.fst_add,Prod.snd_add]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    ring
  map_smul' c x:=by
    funext s
    simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    ring

theorem rowRecip_range (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (u v:Fin 3→K)
    (h0:∃ a:Fin 3→K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:Fin 3→K,dotProduct v a=0∧dotProduct u a=1) :
    (rowRecip L u v).range=rowPairAggregate L := by
  classical
  apply le_antisymm
  · rintro w ⟨x,rfl⟩
    change (∑ p,(v p•(x p).val.1-u p•(x p).val.2))∈rowPairAggregate L
    exact Submodule.sum_mem _ (fun p hp=>Submodule.sub_mem _
      (Submodule.smul_mem _ (v p) (rowPair_first_mem L _ (x p).property))
      (Submodule.smul_mem _ (u p) (rowPair_second_mem L _ (x p).property)))
  · apply sup_le
    · rintro w ⟨x,hx,rfl⟩
      obtain ⟨a,hav,hau⟩:=h0
      refine ⟨fun p=>a p•(⟨x,hx⟩:L),?_⟩
      funext s
      change (∑ p,(v p*(a p*x.1 s)-u p*(a p*x.2 s)))=x.1 s
      simp_rw [←mul_assoc]
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul]
      change dotProduct v a*x.1 s-dotProduct u a*x.2 s=x.1 s
      rw [hav,hau,one_mul,zero_mul,sub_zero]
    · rintro w ⟨x,hx,rfl⟩
      obtain ⟨a,hav,hau⟩:=h1
      let b:Fin 3→K:=-a
      have hbv:dotProduct v b=0:=by change dotProduct v (-a)=0;rw [dotProduct_neg,hav,neg_zero]
      have hbu:dotProduct u b=-1:=by change dotProduct u (-a)=-1;rw [dotProduct_neg,hau]
      refine ⟨fun p=>b p•(⟨x,hx⟩:L),?_⟩
      funext s
      change (∑ p,(v p*(b p*x.1 s)-u p*(b p*x.2 s)))=x.2 s
      simp_rw [←mul_assoc]
      rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul]
      change dotProduct v b*x.1 s-dotProduct u b*x.2 s=x.2 s
      rw [hbv,hbu,zero_mul,neg_mul,one_mul,zero_sub,neg_neg]

theorem rowRecip_kernel_rank (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (u v:Fin 3→K)
    (h0:∃ a:Fin 3→K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:Fin 3→K,dotProduct v a=0∧dotProduct u a=1) :
    Module.finrank K (rowRecip L u v).ker+Module.finrank K (rowPairAggregate L)=3*Module.finrank K L := by
  letI : Module.Free K L := Module.Free.of_divisionRing K L
  letI : ∀ p:Fin 3,Module.Free K L := fun _=>Module.Free.of_divisionRing K L
  have hd:=LinearMap.finrank_range_add_finrank_ker (rowRecip L u v)
  rw [rowRecip_range L u v h0 h1,Module.finrank_pi_fintype (R:=K) (ι:=Fin 3) (M:=fun _=>L)] at hd
  simpa [add_comm] using hd

theorem rowPairAggregate_nonzero (L:Submodule K ((Fin 3→K)×(Fin 3→K))) (hL:L≠⊥) : rowPairAggregate L≠⊥ := by
  intro hz
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hL
  have h0:x.1∈rowPairAggregate L:=rowPair_first_mem L x hx
  have h1:x.2∈rowPairAggregate L:=rowPair_second_mem L x hx
  rw [hz,Submodule.mem_bot] at h0 h1
  exact hx0 (Prod.ext h0 h1)

theorem partial_pair_image_sum_le_four (A0 A1:(Fin 3→K)→ₗ[K]Y) (u v:Fin 3→K)
    (h0:∃ a:Fin 3→K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:Fin 3→K,dotProduct v a=0∧dotProduct u a=1)
    (hd:3≤Module.finrank K (rowRecip (rowPairKernel A0 A1) u v).ker) :
    Module.finrank K (A0.range⊔A1.range : Submodule K Y)≤4 := by
  have hpair:=rowPair_kernel_rank A0 A1
  have hrec:=rowRecip_kernel_rank (rowPairKernel A0 A1) u v h0 h1
  by_contra! hbad
  have hk:Module.finrank K (rowPairKernel A0 A1)=1:=by omega
  have hnon:rowPairKernel A0 A1≠⊥:=by intro hz;rw [hz,finrank_bot] at hk;omega
  have hagg:rowPairAggregate (rowPairKernel A0 A1)≠⊥:=rowPairAggregate_nonzero _ hnon
  have hpos:0<Module.finrank K (rowPairAggregate (rowPairKernel A0 A1)):=by
    by_contra! hz;exact hagg (Submodule.finrank_eq_zero.mp (by omega))
  omega

#print axioms rowRecip_kernel_rank
#print axioms partial_pair_image_sum_le_four
end M3Foundation
