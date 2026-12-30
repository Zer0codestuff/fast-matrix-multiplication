import MixedSlotIndependent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
/-! Full relation uniqueness for a mixed four-bank. All relations involving
the old triple and the independent quartet use only the mixed old label. -/
open scoped BigOperators
namespace M3Low223
variable {K X J N : Type*} [Field K] [AddCommGroup X] [Module K X]
variable [Fintype J] [Fintype N] [DecidableEq J]

theorem mixed_bank_old_only (A:J→X) (B:N→X) (l:J)
    (P Q:Submodule K X) (hdisj:Disjoint P Q)
    (hA:∀i,A i∈P) (hB:∀i,B i∈Q⊔K∙A l)
    (hAli:LinearIndependent K A)
    (f:J→K) (g:N→K)
    (hzero:(∑ i,f i • A i)+(∑ i,g i • B i)=0) :
    ∀j,j≠l→f j=0 := by
  classical
  let s : X := ∑ i,f i • A i
  let t : X := ∑ i,g i • B i
  have hs:s∈P := P.sum_mem (fun i _=>P.smul_mem _ (hA i))
  have ht:t∈Q⊔K∙A l := (Q⊔K∙A l).sum_mem
    (fun i _=>(Q⊔K∙A l).smul_mem _ (hB i))
  have hst:s+t=0 := hzero
  have htp:t∈P := by
    have he:t= -s := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hst)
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
    simp only [ff,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact ht' ▸ hst
  intro j hj
  simpa [ff,hj] using (Fintype.linearIndependent_iff.mp hAli) ff hff j

theorem mixed_bank_relation_ratio (A:J→X) (B:N→X) (l:J)
    (P Q:Submodule K X) (hdisj:Disjoint P Q)
    (hA:∀i,A i∈P) (hB:∀i,B i∈Q⊔K∙A l)
    (hAli:LinearIndependent K A) (hBli:LinearIndependent K B)
    (f f0:J→K) (g g0:N→K) (h0:f0 l≠0)
    (hzero:(∑ i,f i • A i)+(∑ i,g i • B i)=0)
    (hzero0:(∑ i,f0 i • A i)+(∑ i,g0 i • B i)=0) :
    ∀ j,g j=(f l/f0 l)*g0 j:=by
  classical
  let c:=f l/f0 l
  let ff:J→K:=fun i=>f i-c*f0 i
  let gg:N→K:=fun i=>g i-c*g0 i
  have hfl:ff l=0:=by
    simp only [ff,c]
    field_simp
    ring
  have hsum:(∑i,ff i • A i)+(∑i,gg i • B i)=0:=by
    simp only [ff,gg,sub_smul,mul_smul,Finset.sum_sub_distrib,←Finset.smul_sum]
    calc
      _=( (∑i,f i • A i)+(∑i,g i • B i))-
          c • ((∑i,f0 i • A i)+(∑i,g0 i • B i)):=by rw [smul_add]; abel
      _=0:=by rw [hzero,hzero0,smul_zero,sub_zero]
  obtain ⟨_,hg⟩:=mixed_bank_no_cancel A B l P Q hdisj hA hB hAli hBli ff gg hfl hsum
  intro j
  exact sub_eq_zero.mp (congrFun hg j)

#print axioms mixed_bank_old_only
#print axioms mixed_bank_relation_ratio
end M3Low223
