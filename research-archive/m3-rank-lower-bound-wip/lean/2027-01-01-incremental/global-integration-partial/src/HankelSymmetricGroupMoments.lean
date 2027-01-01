import MovingZeroProjectedGroups
import VandermondeMoments

/-! A matched symmetric Hankel first bank supplies nine moments
once each projected group row is aligned with the same quadratic
Veronese. At most two nonaligned responder groups already force
alignment by two scalar moments, via exterior coordinates. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms Module
variable {F:Type*} [Field F]

def symGroupExterior (t:F) (v:Fin 3→F):Fin 3×Fin 3→F :=
  fun p=>affineQuad t p.1*v p.2-affineQuad t p.2*v p.1

theorem affineExterior_zero_same_ray (t:F) (v:Fin 3→F)
    (h:symGroupExterior t v=0):v=v 0 • affineQuad t := by
  funext j
  have hh:=congrFun h (0,j)
  change affineQuad t 0*v j-affineQuad t j*v 0=0 at hh
  have h0:affineQuad t 0=1:=by simp [affineQuad]
  rw [h0,one_mul] at hh
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [sub_eq_zero.mp hh,mul_comm]

theorem two_exception_group_exterior_zero {n:Nat} (t:Fin n→F) (ht:Function.Injective t)
    (v:Fin n→Fin 3→F) (L:Finset (Fin n)) (hL:L.card≤2)
    (hPassive:∀ j∉L,symGroupExterior (t j) (v j)=0)
    (h0:∑ j:Fin n,symGroupExterior (t j) (v j)=0)
    (h1:∑ j:Fin n,t j • symGroupExterior (t j) (v j)=0):
    ∀ j,symGroupExterior (t j) (v j)=0 := by
  have h0':∑ j∈L,symGroupExterior (t j) (v j)=0:=by
    rw [Finset.sum_subset (Finset.subset_univ L) (fun j _ hj=>hPassive j hj)]
    exact h0
  have h1':∑ j∈L,t j • symGroupExterior (t j) (v j)=0:=by
    rw [Finset.sum_subset (Finset.subset_univ L) (fun j _ hj=>by rw [hPassive j hj,smul_zero])]
    exact h1
  let m:=L.card
  let e:Fin m≃↥L:=(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let tt:Fin m→F:=fun j=>t (e j).val
  have hti:Function.Injective tt:=ht.comp (Subtype.val_injective.comp e.injective)
  intro j
  by_cases hj:j∈L
  · let jj:=e.symm ⟨j,hj⟩
    let z:Fin m→Fin 3×Fin 3→F:=fun i=>symGroupExterior (tt i) (v (e i).val)
    have hm(k:Fin m):∑i:Fin m,(tt i)^k.val • z i=0:=by
      have hk:k.val=0∨k.val=1:=by omega
      rcases hk with hk|hk
      · simp_rw [hk,pow_zero,one_smul]
        calc
          _=∑i:↥L,symGroupExterior (t i.val) (v i.val):=Fintype.sum_equiv e _ _ (fun _=>rfl)
          _=∑i∈L,symGroupExterior (t i) (v i):=(Finset.sum_subtype L (fun _=>Iff.rfl) (fun i:Fin n=>symGroupExterior (t i) (v i))).symm
          _=0:=h0'
      · simp_rw [hk,pow_one]
        calc
          _=∑i:↥L,t i.val • symGroupExterior (t i.val) (v i.val):=Fintype.sum_equiv e _ _ (fun _=>rfl)
          _=∑i∈L,t i • symGroupExterior (t i) (v i):=(Finset.sum_subtype L (fun _=>Iff.rfl) (fun i:Fin n=>t i • symGroupExterior (t i) (v i))).symm
          _=0:=h1'
    have hz:=vector_moments_zero tt hti z hm jj
    have hJ:e jj=⟨j,hj⟩:=e.apply_symm_apply _
    simpa [z,tt,hJ] using hz
  · exact hPassive j hj

set_option pp.fullNames true
#print axioms affineExterior_zero_same_ray
#print axioms two_exception_group_exterior_zero
end M3Integration
