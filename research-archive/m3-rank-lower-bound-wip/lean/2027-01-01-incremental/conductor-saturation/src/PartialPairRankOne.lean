import PartialPairRankBudget
import ThreeDimPairRankOne
/-! If the full conductor is zero, a three-dimensional partial-pair
code in the row-reciprocity kernel excludes rank-one row pencils.
Abstract condition `NoProportional` forbids a nonzero pair with
proportional physical matrices. -/
namespace M3Foundation
open Module
variable {K : Type*} [Field K] [IsAlgClosed K]

abbrev RowVector (K:Type*) := Fin 3→K

def PairNoProportional (L:Submodule K (RowVector K×RowVector K))
    (E:Submodule K (Fin 3→L)) : Prop :=
    ∀ x∈E, ((∀ p,(x p).val.1=0) ∨ ∃ c:K,∀ p,(x p).val.2=c•(x p).val.1)→x=0

noncomputable def pairAlongColumn (L:Submodule K (RowVector K×RowVector K)) (w:L) :
    RowVector K→ₗ[K](Fin 3→L) where
  toFun a p:=a p•w
  map_add' a b:=by funext p;exact add_smul (a p) (b p) w
  map_smul' c a:=by funext p;exact (smul_smul c (a p) w).symm

theorem pairAlongColumn_injective (L:Submodule K (RowVector K×RowVector K)) (w:L) (hw:w≠0) :
    Function.Injective (pairAlongColumn L w) := by
  intro a b he
  funext p
  have hh:=congrFun he p
  change a p•w=b p•w at hh
  apply sub_eq_zero.mp
  have hz : (a p-b p)•w=0 := (sub_smul (a p) (b p) w).trans (sub_eq_zero.mpr hh)
  exact (smul_eq_zero.mp hz).resolve_right hw

noncomputable def dotFunctional (v:RowVector K) : RowVector K→ₗ[K]K where
  toFun a:=dotProduct v a
  map_add' a b:=dotProduct_add v a b
  map_smul' c a:=by rw [dotProduct_smul];rfl

theorem dotFunctional_kernel_ge_two (v:RowVector K) : 2≤Module.finrank K (dotFunctional v).ker := by
  have hh:=LinearMap.finrank_range_add_finrank_ker (dotFunctional v)
  have he:=Submodule.finrank_le (dotFunctional v).range
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  simp only [Module.finrank_self] at he
  omega

theorem reciprocity_rankone_row_subspace
    (L:Submodule K (RowVector K×RowVector K)) (u v:RowVector K)
    (w:L) (hw:w≠0) (hprop:w.val.1=0∨∃ c:K,w.val.2=c•w.val.1) :
    ∃ B:Submodule K (Fin 3→L), B≤(rowRecip L u v).ker ∧ 2≤Module.finrank K B ∧
      ∀ x∈B,(∀ p,(x p).val.1=0)∨∃ c:K,∀ p,(x p).val.2=c•(x p).val.1 := by
  classical
  rcases hprop with hp|⟨c,hc⟩
  · let D:=(dotFunctional u).ker
    let B:=D.map (pairAlongColumn L w)
    have he:Module.finrank K D=Module.finrank K B:=(Submodule.equivMapOfInjective _ (pairAlongColumn_injective L w hw) _).finrank_eq
    refine ⟨B,?_,by rw [←he];exact dotFunctional_kernel_ge_two u,?_⟩
    · rintro x ⟨a,ha,rfl⟩
      change rowRecip L u v (pairAlongColumn L w a)=0
      funext s
      change (∑ p,(v p*(a p*w.val.1 s)-u p*(a p*w.val.2 s)))=0
      have hd:dotProduct u a=0:=ha
      rw [hp]
      simp only [Pi.zero_apply,mul_zero,zero_mul,zero_sub,←mul_assoc,Finset.sum_neg_distrib,←Finset.sum_mul]
      change -(dotProduct u a*w.val.2 s)=0
      rw [hd,zero_mul,neg_zero]
    · rintro x ⟨a,ha,rfl⟩
      exact Or.inl (fun p=>by change a p•w.val.1=0;rw [hp,smul_zero])
  · let D:=(dotFunctional (v-c•u)).ker
    let B:=D.map (pairAlongColumn L w)
    have he:Module.finrank K D=Module.finrank K B:=(Submodule.equivMapOfInjective _ (pairAlongColumn_injective L w hw) _).finrank_eq
    refine ⟨B,?_,by rw [←he];exact dotFunctional_kernel_ge_two _,?_⟩
    · rintro x ⟨a,ha,rfl⟩
      change rowRecip L u v (pairAlongColumn L w a)=0
      funext s
      change (∑ p,(v p*(a p*w.val.1 s)-u p*(a p*w.val.2 s)))=0
      have hd:dotProduct (v-c•u) a=0:=ha
      rw [hc]
      calc
        _ = ∑ p,((v p-c*u p)*a p)*w.val.1 s := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [Pi.smul_apply,smul_eq_mul] <;> ring
        _=0:=by rw [←Finset.sum_mul];change dotProduct (v-c•u) a*w.val.1 s=0;rw [hd,zero_mul]
    · rintro x ⟨a,ha,rfl⟩
      refine Or.inr ⟨c,fun p=>?_⟩
      change a p•w.val.2=c•(a p•w.val.1)
      rw [hc,smul_smul,smul_smul,mul_comm]

theorem nonzero_intersection_of_rank_sum
    {V:Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (A B H:Submodule K V) (hA:A≤H) (hB:B≤H)
    (hd:Module.finrank K H<Module.finrank K A+Module.finrank K B) : ∃ x∈A,x∈B ∧ x≠0 := by
  have hsup:=Submodule.finrank_mono (sup_le hA hB)
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq A B
  have hne:A⊓B≠⊥:=by intro hz;rw [hz,finrank_bot] at hdim;omega
  obtain ⟨x,hx,hx0⟩:=(Submodule.ne_bot_iff _).mp hne
  exact ⟨x,hx.1,hx.2,hx0⟩

theorem rowPair_rankone_free_of_large_code
    (L:Submodule K (RowVector K×RowVector K)) (u v:RowVector K) (hL:Module.finrank K L=2)
    (E:Submodule K (Fin 3→L)) (hE:3≤Module.finrank K E) (hno:PairNoProportional L E)
    (hER:E≤(rowRecip L u v).ker)
    (h0:∃ a:RowVector K,dotProduct v a=1∧dotProduct u a=0)
    (h1:∃ a:RowVector K,dotProduct v a=0∧dotProduct u a=1) :
    ∀ w:L,w≠0→¬(w.val.1=0∨∃ c:K,w.val.2=c•w.val.1) := by
  classical
  let S:=rowPairAggregate L
  by_cases hs:2≤Module.finrank K S
  · intro w hw hprop
    obtain ⟨B,hBR,hB,hP⟩:=reciprocity_rankone_row_subspace L u v w hw hprop
    have hdim:=rowRecip_kernel_rank L u v h0 h1
    change Module.finrank K (rowRecip L u v).ker+Module.finrank K S=3*Module.finrank K L at hdim
    rw [hL] at hdim
    have hcut:Module.finrank K (rowRecip L u v).ker<Module.finrank K E+Module.finrank K B:=by omega
    obtain ⟨x,hx,hxB,hx0⟩:=nonzero_intersection_of_rank_sum E B (rowRecip L u v).ker hER hBR hcut
    exact hx0 (hno x hx (hP x hxB))
  · exfalso
    have hS0:S≠⊥:=rowPairAggregate_nonzero L (fun hz=>by rw [hz,finrank_bot] at hL;omega)
    obtain ⟨a,ha,ha0⟩:=(Submodule.ne_bot_iff _).mp hS0
    have hS:K∙a=S:=Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ha) (by rw [finrank_span_singleton ha0];omega)
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord ha0
    let f:(Fin 3→L)→ₗ[K](RowVector K×RowVector K) := {
      toFun x:=(fun p=>(x p).val.1 j,fun p=>(x p).val.2 j)
      map_add' x y:=rfl
      map_smul' c x:=rfl }
    have hinj : Function.Injective f := by
      intro x y he
      funext p;apply Subtype.ext;apply Prod.ext
      · have hk:(x p).val.1-(y p).val.1∈S := rowPair_first_mem L _ (L.sub_mem (x p).property (y p).property)
        rw [←hS] at hk
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hk
        have hh:=congrFun hc j
        have hxy:=congrArg (fun w:RowVector K×RowVector K=>w.1 p) he
        change (x p).val.1 j=(y p).val.1 j at hxy
        change c*a j=(x p).val.1 j-(y p).val.1 j at hh
        rw [hxy,sub_self] at hh
        have hcz: c=0 := (mul_eq_zero.mp hh).resolve_right hj
        rw [hcz,zero_smul] at hc
        exact sub_eq_zero.mp hc.symm
      · have hk:(x p).val.2-(y p).val.2∈S := rowPair_second_mem L _ (L.sub_mem (x p).property (y p).property)
        rw [←hS] at hk
        obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hk
        have hh:=congrFun hc j
        have hxy:=congrArg (fun w:RowVector K×RowVector K=>w.2 p) he
        change (x p).val.2 j=(y p).val.2 j at hxy
        change c*a j=(x p).val.2 j-(y p).val.2 j at hh
        rw [hxy,sub_self] at hh
        have hcz: c=0 := (mul_eq_zero.mp hh).resolve_right hj
        rw [hcz,zero_smul] at hc
        exact sub_eq_zero.mp hc.symm
    have hdim:Module.finrank K (E.map f)=Module.finrank K E := (Submodule.equivMapOfInjective f hinj E).finrank_eq.symm
    obtain ⟨y,hy,hy0,hyP⟩:=threeDim_pair_space_has_rankone (E.map f) (by simp [Module.finrank_fintype_fun_eq_card]) (by rwa [hdim])
    obtain ⟨x,hx,rfl⟩:=hy
    have hz : ∀ b∈S,b j=0→b=0 := by
      intro b hb hb0
      rw [←hS] at hb
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hb
      have hh:=congrFun hc j
      change c*a j=b j at hh
      rw [hb0] at hh
      rw [(mul_eq_zero.mp hh).resolve_right hj,zero_smul] at hc
      exact hc.symm
    apply hy0
    rw [hno x hx ?_,map_zero]
    rcases hyP with hy|⟨c,hy⟩
    · exact Or.inl (fun p=>hz _ (rowPair_first_mem L _ (x p).property) (congrFun hy p))
    · refine Or.inr ⟨c,fun p=>sub_eq_zero.mp (hz _ ?_ ?_)⟩
      · exact S.sub_mem (rowPair_second_mem L _ (x p).property) (S.smul_mem c (rowPair_first_mem L _ (x p).property))
      · change (x p).val.2 j-c*(x p).val.1 j=0
        exact sub_eq_zero.mpr (congrFun hy p)

#print axioms reciprocity_rankone_row_subspace
#print axioms rowPair_rankone_free_of_large_code
end M3Foundation
