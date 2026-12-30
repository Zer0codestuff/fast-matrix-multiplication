import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-! An all-characteristic mixed-bank lemma. This is the linear-algebra
reason an exact rank-four residual quartet forces its mixed old slot. -/
open scoped BigOperators
namespace M3Low223
variable {K X J N : Type*} [Field K] [AddCommGroup X] [Module K X]
variable [Fintype J] [Fintype N] [DecidableEq J]

theorem mixed_bank_no_cancel (A:J→X) (B:N→X) (l:J)
    (P Q:Submodule K X) (hdisj:Disjoint P Q)
    (hA:∀i,A i∈P) (hB:∀i,B i∈Q⊔K∙A l)
    (hAli:LinearIndependent K A) (hBli:LinearIndependent K B)
    (f:J→K) (g:N→K) (hfl:f l=0)
    (hzero:(∑ i,f i • A i)+(∑ i,g i • B i)=0) :
    f=0 ∧ g=0 := by
  classical
  let s : X := ∑ i,f i • A i
  let t : X := ∑ i,g i • B i
  have hs:s∈P := P.sum_mem (fun i _=>P.smul_mem _ (hA i))
  have ht:t∈Q⊔K∙A l := (Q⊔K∙A l).sum_mem
    (fun i _=>(Q⊔K∙A l).smul_mem _ (hB i))
  have hst:s+t=0 := hzero
  have htp:t∈P := by
    have he:t= -s := by exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hst)
    rw [he]; exact P.neg_mem hs
  obtain ⟨u,hu,v,hv,hut⟩ := Submodule.mem_sup.mp ht
  have hvp:v∈P := (Submodule.span_singleton_le_iff_mem _ _).mpr (hA l) hv
  have hup:u∈P := by
    have he:u=t-v := by rw [←hut,add_sub_cancel_right]
    rw [he]; exact P.sub_mem htp hvp
  have hu0:u=0 := Submodule.disjoint_def.mp hdisj u hup hu
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hv
  have ht' : t=z • A l := by rw [hu0,zero_add,←hz] at hut; exact hut.symm
  let ff : J→K := fun i=>f i + if i=l then z else 0
  have hff : ∑ i,ff i • A i=0 := by
    simp only [ff,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact ht' ▸ hst
  have hfc := (Fintype.linearIndependent_iff.mp hAli) ff hff
  have hz0:z=0 := by simpa [ff,hfl] using hfc l
  have hf0 : f=0 := by
    funext i
    simpa [ff,hz0] using hfc i
  have ht0 : t=0 := by simp [ht',hz0]
  have hg0 : g=0 := by
    funext i
    exact (Fintype.linearIndependent_iff.mp hBli) g ht0 i
  exact ⟨hf0,hg0⟩

#print axioms mixed_bank_no_cancel
end M3Low223
