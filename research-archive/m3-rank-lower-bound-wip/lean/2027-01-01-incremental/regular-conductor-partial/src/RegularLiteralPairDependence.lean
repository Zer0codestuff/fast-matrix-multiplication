import RegularFiniteRankOpenN
import RegularRankOneFamilyAlternative
/-! Pointwise dependence of two fixed linear maps is exactly the
rank-one linear family dichotomy. A fixed line is represented by
an elementary wedge shadow into a uniform ambient space, so finite
polynomial opens may be chosen simultaneously for many label sets. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I V Y:Type*} [Field K] [Fintype I] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

def pairFamilyMap (P Q:V→ₗ[K]Y):V→ₗ[K]((Fin 2→K)→ₗ[K]Y) where
  toFun x:={toFun y:=y 0•P x+y 1•Q x
            map_add' x y:=by simp [Pi.add_apply,add_smul];abel
            map_smul' t y:=by simp [Pi.smul_apply,smul_eq_mul,smul_add,smul_smul]}
  map_add' x y:=by ext v;simp [map_add,smul_add];abel
  map_smul' t x:=by ext v;simp [map_smul,smul_add,smul_smul,mul_comm]

theorem pairFamilyMap_rank_le_one (P Q:V→ₗ[K]Y) (x:V) (h:¬LinearIndependent K ![P x,Q x]) :
    Module.finrank K (pairFamilyMap P Q x).range≤1:=by
  have hn:¬Function.Injective (pairFamilyMap P Q x):=by
    intro hi
    apply h
    apply Fintype.linearIndependent_iff.mpr
    intro u hu
    have he:u=0:=hi (by
      rw [map_zero]
      change u 0•P x+u 1•Q x=0
      simpa [Fin.sum_univ_two] using hu)
    intro i;rw [he];rfl
  have hk:(pairFamilyMap P Q x).ker≠⊥:=fun he=>hn (LinearMap.ker_eq_bot.mp he)
  have hd0:0<Module.finrank K (pairFamilyMap P Q x).ker:=Nat.pos_of_ne_zero (fun he=>hk (Submodule.finrank_eq_zero.mp he))
  have hh:=(pairFamilyMap P Q x).finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  omega

theorem pair_maps_pointwise_dependent (P Q:V→ₗ[K]Y) (hQ:Q≠0)
    (h:∀ x,¬LinearIndependent K ![P x,Q x]):
    (∃ t:K,P=t•Q)∨∃ H:Submodule K Y,Module.finrank K H≤1∧P.range≤H∧Q.range≤H:=by
  rcases rankOne_family_line_or_nonzero_kernel (pairFamilyMap P Q)
    (by rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin]) (fun x=>pairFamilyMap_rank_le_one P Q x (h x)) with h|h
  · obtain ⟨H,hH,hle⟩:=h
    right
    refine ⟨H,hH,?_,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact hle x ⟨![1,0],by simp [pairFamilyMap]⟩
    · rintro _ ⟨x,rfl⟩
      exact hle x ⟨![0,1],by simp [pairFamilyMap]⟩
  · obtain ⟨E,hE,hEker⟩:=h
    obtain ⟨v,hv,hv0⟩:=(Submodule.ne_bot_iff _).mp hE
    have he(x:V):v 0•P x+v 1•Q x=0:=hEker x hv
    have hv0':v 0≠0:=by
      intro hz
      have hv1:v 1≠0:=by
        intro he;apply hv0;funext i;fin_cases i <;> simp [hz,he]
      apply hQ
      ext x
      have hh:=he x
      rw [hz,zero_smul,zero_add] at hh
      exact (smul_eq_zero.mp hh).resolve_left hv1
    left
    refine ⟨-(v 0)⁻¹*v 1,?_⟩
    apply LinearMap.ext
    intro x
    change P x=(-(v 0)⁻¹*v 1)•Q x
    have heq:v 0•P x=-(v 1•Q x):=by
      calc
        _ = (v 0•P x+v 1•Q x)-(v 1•Q x):=by abel
        _ = _ := by rw [he x,zero_sub]
    calc
      P x=(v 0)⁻¹•(v 0•P x):=by rw [smul_smul,inv_mul_cancel₀ hv0',one_smul]
      _ = _ := by rw [heq,smul_neg,smul_smul,neg_mul,neg_smul]

noncomputable def lineShadow (t:I→K) : (I→K)→ₗ[K]((I→K)×(I×I→K)) := by
  classical
  exact if t=0 then (LinearMap.inl K (I→K) (I×I→K)) else {
    toFun x:=(0,fun ij=>t ij.1*x ij.2-t ij.2*x ij.1)
    map_add' x y:=by
      apply Prod.ext
      · change (0:I→K)=0+0;simp
      · funext ij;simp [Pi.add_apply];ring
    map_smul' s x:=by
      apply Prod.ext
      · change (0:I→K)=s•0;simp
      · funext ij;simp [Pi.smul_apply,smul_eq_mul];ring}

theorem lineShadow_ker (t:I→K):(lineShadow t).ker=K∙t:=by
  classical
  by_cases ht:t=0
  · subst t
    rw [Submodule.span_zero_singleton]
    simp only [lineShadow,if_pos rfl]
    exact LinearMap.ker_eq_bot.mpr (by intro x y he;exact congrArg Prod.fst he)
  · apply le_antisymm
    · intro x hx
      obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ht
      have h0:=LinearMap.mem_ker.mp hx
      rw [lineShadow,if_neg ht] at h0
      have hh:=congrFun (congrArg Prod.snd h0)
      refine Submodule.mem_span_singleton.mpr ⟨x i/t i,?_⟩
      funext j
      change x i/t i*t j=x j
      have he:t i*x j-t j*x i=0:=hh (i,j)
      field_simp [hi]
      linear_combination -he
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      apply LinearMap.mem_ker.mpr
      rw [lineShadow,if_neg ht]
      apply Prod.ext <;> try rfl
      funext ij
      change t ij.1*t ij.2-t ij.2*t ij.1=0
      ring

#print axioms pair_maps_pointwise_dependent
#print axioms lineShadow_ker
end M3Atoms
