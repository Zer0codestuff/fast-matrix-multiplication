import PartialPairRankOne
import NativePartialPair
/-! A rank-one-free two-dimensional row-pencil with aggregate rank
three produces a projective quadratic evaluation parametrization.
The six homogeneous quadrics have a nontrivial relation on it because
their pullbacks are binary quartics. No smoothness assumption. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem rowPair_rankone_free_aggregate_three
    (L:Submodule K (RowVector K×RowVector K)) (hL:Module.finrank K L=2)
    (hfree:∀ w:L,w≠0→¬(w.val.1=0∨∃ c:K,w.val.2=c•w.val.1)) :
    Module.finrank K (rowPairAggregate L)=3 := by
  let S:=rowPairAggregate L
  have hS:=Submodule.finrank_le S
  have hV:Module.finrank K (RowVector K)=3:=by simp [Module.finrank_fintype_fun_eq_card]
  rw [hV] at hS
  by_contra hn
  change Module.finrank K S≠3 at hn
  have hS':Module.finrank K S≤2:=by omega
  let f:L→ₗ[K](S×S):={
    toFun w:=(⟨w.val.1,rowPair_first_mem L _ w.property⟩,⟨w.val.2,rowPair_second_mem L _ w.property⟩)
    map_add' x y:=rfl
    map_smul' c w:=rfl }
  have hf:Function.Injective f:=by intro x y he;apply Subtype.ext;exact Prod.ext (congrArg (fun w:S×S=>w.1.val) he) (congrArg (fun w:S×S=>w.2.val) he)
  have hr:=LinearMap.finrank_range_of_inj hf
  rw [hL] at hr
  have hpos:0<Module.finrank K S:=by
    have hb:=Submodule.finrank_le f.range
    rw [hr,Module.finrank_prod] at hb
    omega
  obtain ⟨z,hz,hz0,hzP⟩:=fullDim_pair_space_has_rankone f.range hpos (by omega)
  obtain ⟨w,rfl⟩:=hz
  have hw:w≠0:=by intro he;rw [he,map_zero] at hz0;exact hz0 rfl
  apply hfree w hw
  rcases hzP with he|⟨c,he⟩
  · exact Or.inl (congrArg Subtype.val he)
  · exact Or.inr ⟨c,congrArg Subtype.val he⟩

theorem rowPair_ratio_eval_independent
    (L:Submodule K (RowVector K×RowVector K))
    (hfree:∀ w:L,w≠0→¬(w.val.1=0∨∃ c:K,w.val.2=c•w.val.1))
    (x y:L) (hxy:LinearIndependent K (![x,y]:Fin 2→L)) (m n:K) (hm:m≠0) :
    LinearIndependent K (![m•x.val.2-n•x.val.1,m•y.val.2-n•y.val.1]:Fin 2→RowVector K) := by
  have hf (w:L) (he:m•w.val.2-n•w.val.1=0):w=0 := by
    by_contra hw
    apply hfree w hw
    refine Or.inr ⟨m⁻¹*n,?_⟩
    have he':m•w.val.2=n•w.val.1:=sub_eq_zero.mp he
    rw [←smul_smul,←he',smul_smul,inv_mul_cancel₀ hm,one_smul]
  let f:L→ₗ[K]RowVector K := {
    toFun w:=m•w.val.2-n•w.val.1
    map_add' x y:=by simp [smul_add,add_sub_add_comm]
    map_smul' c x:=by simp [smul_sub,smul_smul,mul_comm] }
  have hfi:Function.Injective f:=LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff f.ker).mpr (fun w hw=>hf w hw))
  convert hxy.map' f (LinearMap.ker_eq_bot.mpr hfi) using 1
  funext k
  fin_cases k <;> rfl

theorem nativePairRep_no_proportional_of_first_zero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta u v:Fin 3→K)
    (hm:∀ i,T.maskLin eta u i≠0) (hg:MaskRatioGeneric (T.maskSpace eta) (T.maskLin eta u) (T.maskLin eta v))
    (hD:T.conductorD eta=⊥) :
    PairNoProportional (rowPairKernel (h.secondRowMap eta u) (h.secondRowMap eta v)) (h.nativePairRep eta u v).range := by
  rintro x ⟨d,rfl⟩ hx
  let m:=T.maskLin eta u
  let n:=T.maskLin eta v
  let E:=partialFirstCond T.testCode m n
  let C0:=h.partialRepLin E m (fun d hd=>hd.1)
  let C1:=h.partialRepLin E n (fun d hd=>hd.2)
  have hd0:d=0:=by
    apply Subtype.ext
    rcases hx with hx|⟨c,hc⟩
    · have hC:C0 d=0 := by
        ext p s
        exact congrFun (hx p) s
      have hh:=h.partialRepLin_gamma E m (fun d hd=>hd.1) d
      change T.gammaLin (C0 d)=m*d.val at hh
      rw [hC,map_zero] at hh
      exact (diagMul_injective_of_full_support m hm) (by change m*d.val=m*0;rw [hh.symm,mul_zero])
    · have hC:C1 d=c•C0 d := by
        ext p s
        exact congrFun (hc p) s
      have hh:=congrArg T.gammaLin hC
      rw [map_smul] at hh
      rw [show T.gammaLin (C1 d)=n*d.val from h.partialRepLin_gamma E n (fun d hd=>hd.2) d,
        show T.gammaLin (C0 d)=m*d.val from h.partialRepLin_gamma E m (fun d hd=>hd.1) d] at hh
      have hfull:=proportional_partial_is_full T.testCode (T.maskSpace eta) m n d.val hm hg d.property c hh
      change d.val∈T.conductorD eta at hfull
      rwa [hD,Submodule.mem_bot] at hfull
  rw [hd0,map_zero]

#print axioms rowPair_rankone_free_aggregate_three
#print axioms rowPair_ratio_eval_independent
#print axioms nativePairRep_no_proportional_of_first_zero
end M3Foundation
