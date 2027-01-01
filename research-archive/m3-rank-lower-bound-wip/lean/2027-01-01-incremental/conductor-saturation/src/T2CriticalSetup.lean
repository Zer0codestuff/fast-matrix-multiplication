import CriticalPairVeronese
import SecondPairRelation
import BinaryQuarticRelation
/-! Native t=2 q=4 gives the critical binary mask pencil on all active
labels, using the existing zero-free critical pair theorem. The
quadratic Veronese identities hold even at zero second labels as
conditional statements. -/
open scoped BigOperators Matrix
namespace M3Foundation
open Module M3Conductor M3Atoms
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I]

theorem MatrixTape.BrentExact.critical_second_mask_coordinates_basis
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (eta:Fin 3→K)
    (heta:eta≠0) (h1:1∈T.maskSpace eta)
    (hnz:∀ u:Fin 3→K,u≠0→∀ B:Matrix (Fin 3) (Fin 3) K,
      (∀ i,T.maskLin eta u i*T.beta B i=0)→B=0)
    (z0 z1:T.secondZ eta)
    (hZ:∀ z:T.secondZ eta,∃ a b:K,z=a•z0+b•z1)
    (hZi:∀ a b:K,(a≠0∨b≠0)→a•z0+b•z1≠0)
    (hq:Module.finrank K (productSpan (T.maskSpace eta) (T.secondZ eta))=4) :
    ∃ u0 u1 u2:Fin 3→K, (∀ u:Fin 3→K,∃ a b c:K,u=a•u0+b•u1+c•u2) ∧
        ∀ i:I,z0.val i≠0∨z1.val i≠0→∃ c:K,c≠0∧
          T.maskLin eta u0 i=c*z1.val i^2∧T.maskLin eta u1 i= -c*z0.val i*z1.val i∧T.maskLin eta u2 i=c*z0.val i^2 := by
  let Z:=T.secondZ eta
  let M:=T.maskSpace eta
  have hM:Module.finrank K M=3:=by simpa using h.finrank_maskSpace eta heta
  have hz1:z1.val≠0:=by intro he;exact hZi 0 1 (Or.inr one_ne_zero) (by simp [show z1=0 from Subtype.ext he])
  have hz0:z0.val∉K∙z1.val:=by
    intro he
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp he
    have hh:a•z1=z0:=Subtype.ext ha
    apply hZi 1 (-a) (Or.inl one_ne_zero)
    apply Subtype.ext
    funext j
    have he:=congrFun ha j
    change a*z1.val j=z0.val j at he
    change (1:K)*z0.val j+(-a)*z1.val j=0
    linear_combination -he
  have hspan:Submodule.span K ({z0.val,z1.val}:Set (I→K))=Z:=by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl <;> exact Subtype.property _
    · intro z hz
      obtain ⟨a,b,he⟩:=hZ ⟨z,hz⟩
      have hh:z=a•z0.val+b•z1.val:=congrArg Subtype.val he
      rw [hh]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hzero:∀ m∈M,∀ d∈Submodule.span K ({z0.val,z1.val}:Set (I→K)),m≠0→d≠0→m*d≠0:=by
    rintro m ⟨u,rfl⟩ d hd hm hd0
    rw [hspan] at hd
    exact h.secondCode_mul_ne_zero eta h1 hnz u (fun h0=>hm (by rw [h0,map_zero])) ⟨d,hd⟩ (fun he=>hd0 (congrArg Subtype.val he))
  obtain ⟨m0,m1,m2,hMb,hcoord⟩:=criticalPair_veronese_coordinates M z0.val z1.val hz1 hz0 hM h1 (by rwa [hspan]) hzero
  obtain ⟨u0,hu0⟩:=m0.property
  obtain ⟨u1,hu1⟩:=m1.property
  obtain ⟨u2,hu2⟩:=m2.property
  have hmask:Function.Injective (T.maskLin eta) := by
    obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord heta
    intro u v he
    have he' := h.alphaLin_injective he
    funext p
    exact mul_left_cancel₀ hq (congrFun (congrFun he' q) p)
  refine ⟨u0,u1,u2,?_,?_⟩
  · intro u
    have hu: (⟨T.maskLin eta u,⟨u,rfl⟩⟩:M)∈K∙m0⊔K∙m1⊔K∙m2:=by rw [hMb];exact Submodule.mem_top
    obtain ⟨w,hw,z,hz,he⟩:=Submodule.mem_sup.mp hu
    obtain ⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp hw
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
    obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hy
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hz
    have hh:(⟨T.maskLin eta u,⟨u,rfl⟩⟩:M)=a•m0+b•m1+c•m2:=by rw [ha,hb,hc,hxy,he]
    refine ⟨a,b,c,hmask ?_⟩
    simp only [map_add,map_smul,hu0,hu1,hu2]
    exact congrArg Subtype.val hh
  · intro i hi
    obtain ⟨c,hc,h0,h1',h2⟩:=hcoord i hi
    exact ⟨c,hc,by rw [hu0,h0],by rw [hu1,h1'],by rw [hu2,h2]⟩

#print axioms MatrixTape.BrentExact.critical_second_mask_coordinates_basis
end M3Foundation
