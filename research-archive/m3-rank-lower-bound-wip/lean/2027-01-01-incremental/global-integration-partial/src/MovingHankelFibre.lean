import MovingHankelKernel
import VandermondeMoments

/-! Exact affine normal kernel at a Veronese direction.
The test matrix is polynomial divisibility by z−t, and the
six Hankel dot products form a scalar geometric progression.
This is the rank4/5/6 case split without any geometric theorem. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {F:Type*} [Field F]

def rootFactorLin (t:F) : (Fin 2×Fin 3→F)→ₗ[F](Fin 3×Fin 3→F) :=
  shortToLong 1 - t • shortToLong 0

def evalLong (t:F): (Fin 3×Fin 3→F)→ₗ[F](Fin 3→F) where
  toFun x q:=x (0,q)+t*x (1,q)+t^2*x (2,q)
  map_add' x y:=by funext q;change _=_;simp;ring
  map_smul' c x:=by funext q;change _=_;simp;ring

theorem rootFactor_cells (t:F) (x:Fin 2×Fin 3→F) (q:Fin 3):
    rootFactorLin t x (0,q)= -t*x (0,q)∧
    rootFactorLin t x (1,q)=x (0,q)-t*x (1,q)∧
    rootFactorLin t x (2,q)=x (1,q) := by
  simp [rootFactorLin,shortToLong,Pi.smul_apply,smul_eq_mul]

theorem rootFactorLin_injective (t:F) : Function.Injective (rootFactorLin t) := by
  intro x y he
  have h1(q:Fin 3):x (1,q)=y (1,q):=by
    have hh:=congrFun he (2,q)
    rwa [(rootFactor_cells t x q).2.2,(rootFactor_cells t y q).2.2] at hh
  have h0(q:Fin 3):x (0,q)=y (0,q):=by
    have hh:=congrFun he (1,q)
    rw [(rootFactor_cells t x q).2.1,(rootFactor_cells t y q).2.1,h1] at hh
    linear_combination hh
  funext j
  rcases j with ⟨p,q⟩
  fin_cases p
  · exact h0 q
  · exact h1 q

theorem rootFactor_range_eq_ker (t:F):(rootFactorLin t).range=(evalLong t).ker := by
  apply le_antisymm
  · rintro w ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext q
    change rootFactorLin t x (0,q)+t*rootFactorLin t x (1,q)+t^2*rootFactorLin t x (2,q)=0
    rw [(rootFactor_cells t x q).1,(rootFactor_cells t x q).2.1,(rootFactor_cells t x q).2.2]
    ring
  · intro w hw
    let x:Fin 2×Fin 3→F:=fun j=>if j.1=0 then w (1,j.2)+t*w (2,j.2) else w (2,j.2)
    refine ⟨x,?_⟩
    funext j
    rcases j with ⟨p,q⟩
    have hh:=congrFun (LinearMap.mem_ker.mp hw) q
    change w (0,q)+t*w (1,q)+t^2*w (2,q)=0 at hh
    fin_cases p
    · change rootFactorLin t x (0,q)=w (0,q)
      rw [(rootFactor_cells t x q).1]
      simp [x]
      linear_combination -hh
    · change rootFactorLin t x (1,q)=w (1,q)
      rw [(rootFactor_cells t x q).2.1]
      simp [x]
    · change rootFactorLin t x (2,q)=w (2,q)
      rw [(rootFactor_cells t x q).2.2]
      simp [x]

def veronese6 (t:F):Fin 6→F:=fun j=>t^j.val

theorem geometric_recurrence_line (t:F) (v:Fin 6→F)
    (h:∀ k:Fin 5,v ⟨k.val+1,by omega⟩=t*v (Fin.castLE (by decide:5≤6) k)) :
    v∈F∙veronese6 t := by
  refine Submodule.mem_span_singleton.mpr ⟨v 0,?_⟩
  funext j
  fin_cases j
  · simp [veronese6]
  · have hh:=h 0
    simp [veronese6] at hh ⊢
    rw [hh]
    ring
  · have h0:=h 0
    have h1:=h 1
    change v 1=t*v 0 at h0
    change v 2=t*v 1 at h1
    change v 0*t^2=v 2
    rw [h1,h0]
    ring
  · have h0:=h 0
    have h1:=h 1
    have h2:=h 2
    change v 1=t*v 0 at h0
    change v 2=t*v 1 at h1
    change v 3=t*v 2 at h2
    change v 0*t^3=v 3
    rw [h2,h1,h0]
    ring
  · have h0:=h 0
    have h1:=h 1
    have h2:=h 2
    have h3:=h 3
    change v 1=t*v 0 at h0
    change v 2=t*v 1 at h1
    change v 3=t*v 2 at h2
    change v 4=t*v 3 at h3
    change v 0*t^4=v 4
    rw [h3,h2,h1,h0]
    ring
  · have h0:=h 0
    have h1:=h 1
    have h2:=h 2
    have h3:=h 3
    have h4:=h 4
    change v 1=t*v 0 at h0
    change v 2=t*v 1 at h1
    change v 3=t*v 2 at h2
    change v 4=t*v 3 at h3
    change v 5=t*v 4 at h4
    change v 0*t^5=v 5
    rw [h4,h3,h2,h1,h0]
    ring

theorem shortToLong_hankel_eval (r:Fin 7→Fin 3→F) (shift:Fin 2)
    (x:Fin 2×Fin 3→F) (k:Fin 5):
    (movingHankel5 r).mulVec (shortToLong shift x) k=
    (movingHankel6 r).mulVec x ⟨k.val+shift.val,by omega⟩ := by
  fin_cases shift <;>
    simp [movingHankel5,movingHankel6,shortToLong,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_two]

theorem hankel_root_recurrence (r:Fin 7→Fin 3→F) (t:F) (x:Fin 2×Fin 3→F) (k:Fin 5):
    (movingHankel5 r).mulVec (rootFactorLin t x) k=
    (movingHankel6 r).mulVec x ⟨k.val+1,by omega⟩-
      t*(movingHankel6 r).mulVec x (Fin.castLE (by decide:5≤6) k) := by
  change ((movingHankel5 r).mulVecLin (rootFactorLin t x)) k=_
  rw [rootFactorLin,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change (movingHankel5 r).mulVec (shortToLong 1 x) k-
    t*(movingHankel5 r).mulVec (shortToLong 0 x) k=_
  rw [shortToLong_hankel_eval,shortToLong_hankel_eval]
  rfl

theorem normal_fibre_exact (r:Fin 7→Fin 3→F) (t:F):
    ((movingHankel5 r).mulVecLin.ker⊓(evalLong t).ker)=
      ((F∙veronese6 t).comap (movingHankel6 r).mulVecLin).map (rootFactorLin t) := by
  apply le_antisymm
  · intro w hw
    have hw':w∈(rootFactorLin t).range:=by rw [rootFactor_range_eq_ker];exact hw.2
    obtain ⟨x,rfl⟩:=hw'
    refine ⟨x,?_ ,rfl⟩
    apply geometric_recurrence_line
    intro k
    have hh:=congrFun (LinearMap.mem_ker.mp hw.1) k
    change (movingHankel5 r).mulVec (rootFactorLin t x) k=0 at hh
    rw [hankel_root_recurrence] at hh
    exact sub_eq_zero.mp hh
  · rintro w ⟨x,hx,rfl⟩
    refine ⟨?_,?_⟩
    · obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hx
      apply LinearMap.mem_ker.mpr
      funext k
      change (movingHankel5 r).mulVec (rootFactorLin t x) k=0
      rw [hankel_root_recurrence]
      have h1:=congrFun ha (⟨k.val+1,by omega⟩:Fin 6)
      have h2:=congrFun ha (Fin.castLE (by decide:5≤6) k)
      change a*t^(k.val+1)=(movingHankel6 r).mulVec x ⟨k.val+1,by omega⟩ at h1
      change a*t^k.val=(movingHankel6 r).mulVec x (Fin.castLE (by decide:5≤6) k) at h2
      rw [←h1,←h2,pow_succ]
      ring
    · rw [←rootFactor_range_eq_ker]
      exact ⟨x,rfl⟩

set_option pp.fullNames true
#print axioms rootFactor_cells
#print axioms rootFactorLin_injective
#print axioms rootFactor_range_eq_ker
#print axioms geometric_recurrence_line
#print axioms hankel_root_recurrence
#print axioms normal_fibre_exact
end M3Integration
