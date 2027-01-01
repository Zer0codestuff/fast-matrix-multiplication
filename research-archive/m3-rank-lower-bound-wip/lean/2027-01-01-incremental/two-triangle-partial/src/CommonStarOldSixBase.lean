import CommonStarMixedCount
import PureNativeSupportSplit

/-! The two old C triple banks together are literal six-vector
bases of the native top-two physical banks. This exact coordinate
certificate proves the required independence after taking any
subset of old overlap labels. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K]

def oldCindex:Fin 6→Fin 11:=![0,1,2,4,9,10]
def oldCslot:Fin 6→TriangleSlots:=fun j=>Sum.inl (oldCindex j)

theorem oldCslot_inj:Function.Injective oldCslot:=by decide

def oldCset:Finset TriangleSlots:=Finset.univ.image oldCslot

theorem oldCset_eq:oldCset=oldKnownSet {0,1,2,4,9,10} ∅:=by decide

theorem oldC_U_independent (C:RawChart K):LinearIndependent K (fun j:Fin 6=>C.U (oldCindex j)):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro z hz
  have he (i j:Fin 3): (∑ k:Fin 6,z k*C.U (oldCindex k) i j)=0:=by
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun hz i) j
  have h00:=he 0 0
  have h02:=he 0 2
  have h01:=he 0 1
  have h10:=he 1 0
  have h11:=he 1 1
  have h12:=he 1 2
  simp [Fin.sum_univ_succ,oldCindex,M3Foundation.TwoTriangle.Chart.U,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
    M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
    Matrix.vecMulVec_apply] at h00 h02 h01 h10 h11 h12
  have z0:z 0=0:=by linear_combination h00
  have z5:z 5=0:=by linear_combination h02
  have z3:z 3=0:=by linear_combination h01-z0+C.x 5*z5
  have z2:z 2=0:=by linear_combination h10
  have z1:z 1=0:=by linear_combination h11
  have z4:z 4=0:=by linear_combination h12-C.x 4*z2
  intro i;fin_cases i <;>assumption

theorem oldC_V_independent (C:RawChart K):LinearIndependent K (fun j:Fin 6=>C.V (oldCindex j)):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro z hz
  have he (i j:Fin 3): (∑ k:Fin 6,z k*C.V (oldCindex k) i j)=0:=by
    simpa [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using congrFun (congrFun hz i) j
  have h00:=he 0 0
  have h01:=he 0 1
  have h10:=he 1 0
  have h11:=he 1 1
  have h20:=he 2 0
  have h21:=he 2 1
  simp [Fin.sum_univ_succ,oldCindex,M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,
    M3Foundation.TwoTriangle.e0,M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
    Matrix.vecMulVec_apply] at h00 h01 h10 h11 h20 h21
  have z3:z 3=0:=by linear_combination h10
  have z0:z 0=0:=by linear_combination h00+z3
  have z5:z 5=0:=by linear_combination h20-C.x 5*z3
  have z1:z 1=0:=by linear_combination h11-z3
  have z4:z 4=0:=by linear_combination h21-C.x 5*z3-z5
  have z2:z 2=0:=by linear_combination h01-z0+z3+C.x 4*z4
  intro i;fin_cases i <;>assumption

theorem oldC_subset_independent (v:TriangleSlots→Mat3 K) (h:LinearIndependent K (fun j:Fin 6=>v (oldCslot j)))
    (O:Finset TriangleSlots) (hO:O⊆oldCset):LinearIndependent K (fun i:{i//i∈O}=>v i.val):=by
  classical
  have hex (i:{i//i∈O}):∃j:Fin 6,oldCslot j=i.val:=by
    obtain ⟨j,hj,hEq⟩:=Finset.mem_image.mp (hO i.property)
    exact ⟨j,hEq⟩
  let f:{i//i∈O}→Fin 6:=fun i=>Classical.choose (hex i)
  have he:∀i:{i//i∈O},oldCslot (f i)=i.val:=fun i=>Classical.choose_spec (hex i)
  have hf:Function.Injective f:=by
    intro i j hh
    apply Subtype.ext
    rw [←he i,←he j,hh]
  have hl:LinearIndependent K (fun i:{i//i∈O}=>v (oldCslot (f i))):=h.comp f hf
  have hh:(fun i:{i//i∈O}=>v (oldCslot (f i)))=(fun i=>v i.val):=by funext i;rw [he]
  rwa [hh] at hl

#print axioms oldC_U_independent
#print axioms oldC_V_independent
#print axioms oldC_subset_independent
end M3TwoTriangle
