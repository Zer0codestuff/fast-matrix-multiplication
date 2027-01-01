import AllFieldFrobBasics
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Sliding Hankel native normal equations. The short kernel of
six consecutive equations injects twice into the physical normal
bank. If the seven row vectors span three, the two copies are
disjoint, proving the Hankel rank is at least four. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor Module
variable {F:Type*} [Field F]

def movingHankel6 (r:Fin 7→Fin 3→F) : Matrix (Fin 6) (Fin 2×Fin 3) F :=
  fun k j=>r ⟨k.val+j.1.val,by omega⟩ j.2

def movingHankel5 (r:Fin 7→Fin 3→F) : Matrix (Fin 5) (Fin 3×Fin 3) F :=
  fun k j=>r ⟨k.val+j.1.val,by omega⟩ j.2

def shortToLong (shift:Fin 2) : (Fin 2×Fin 3→F)→ₗ[F](Fin 3×Fin 3→F) where
  toFun x j:=if h:shift.val≤j.1.val∧j.1.val<shift.val+2 then
    x (⟨j.1.val-shift.val,by omega⟩,j.2) else 0
  map_add' x y:=by funext j;by_cases h:shift.val≤j.1.val∧j.1.val<shift.val+2 <;> simp [h]
  map_smul' c x:=by funext j;by_cases h:shift.val≤j.1.val∧j.1.val<shift.val+2 <;> simp [h]

theorem shortToLong_injective (shift:Fin 2) : Function.Injective (shortToLong (F:=F) shift) := by
  intro x y he
  funext j
  let k:Fin 3:=⟨j.1.val+shift.val,by omega⟩
  have hh:=congrFun he (k,j.2)
  have hk:shift.val≤k.val∧k.val<shift.val+2:=by dsimp [k];omega
  change (if h:shift.val≤k.val∧k.val<shift.val+2 then x (⟨k.val-shift.val,by omega⟩,j.2) else 0)=
    (if h:shift.val≤k.val∧k.val<shift.val+2 then y (⟨k.val-shift.val,by omega⟩,j.2) else 0) at hh
  rw [dif_pos hk,dif_pos hk] at hh
  have hk':(⟨k.val-shift.val,by omega⟩:Fin 2)=j.1:=Fin.ext (by dsimp [k];omega)
  rwa [hk'] at hh

theorem shortToLong_hankel (r:Fin 7→Fin 3→F) (shift:Fin 2)
    (x:Fin 2×Fin 3→F) (hx:x∈(movingHankel6 r).mulVecLin.ker) :
    shortToLong shift x∈(movingHankel5 r).mulVecLin.ker := by
  apply LinearMap.mem_ker.mpr
  funext k
  let j:Fin 6:=⟨k.val+shift.val,by omega⟩
  have hh:=congrFun (LinearMap.mem_ker.mp hx) j
  change (movingHankel5 r).mulVec (shortToLong shift x) k=0
  change (movingHankel6 r).mulVec x j=0 at hh
  fin_cases shift <;>
    simp [movingHankel5,movingHankel6,shortToLong,Matrix.mulVec,dotProduct,
      Fintype.sum_prod_type,Fin.sum_univ_three,Fin.sum_univ_two,j] at hh ⊢ <;> exact hh

theorem short_hankel_shift_disjoint (r:Fin 7→Fin 3→F)
    (hr:∀ v:Fin 3→F,(∀ j:Fin 7,dotProduct (r j) v=0)→v=0) :
    ((movingHankel6 r).mulVecLin.ker.map (shortToLong (F:=F) 0))⊓
      ((movingHankel6 r).mulVecLin.ker.map (shortToLong (F:=F) 1))=⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  obtain ⟨x,hx,hxw⟩:=hw.1
  obtain ⟨y,hy,hyw⟩:=hw.2
  have he:shortToLong (F:=F) 0 x=shortToLong 1 y:=hxw.trans hyw.symm
  have h0(q:Fin 3):x (0,q)=0:=by
    have hh:=congrFun he (0,q)
    simpa [shortToLong] using hh
  have h1(q:Fin 3):y (1,q)=0:=by
    have hh:=congrFun he (2,q)
    simpa [shortToLong] using hh.symm
  have hmid(q:Fin 3):x (1,q)=y (0,q):=by
    have hh:=congrFun he (1,q)
    simpa [shortToLong] using hh
  let v:Fin 3→F:=fun q=>y (0,q)
  have hv:∀ j:Fin 7,dotProduct (r j) v=0:=by
    intro j
    by_cases hj:j.val<6
    · let k:Fin 6:=⟨j.val,hj⟩
      have hh:=congrFun (LinearMap.mem_ker.mp hy) k
      change (movingHankel6 r).mulVec y k=0 at hh
      simpa [movingHankel6,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,k,h1,v] using hh
    · have hJ:j=6:=Fin.ext (by omega)
      subst j
      have hh:=congrFun (LinearMap.mem_ker.mp hx) (5:Fin 6)
      change (movingHankel6 r).mulVec x 5=0 at hh
      simpa [movingHankel6,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,h0,hmid,v] using hh
  have hv0:=hr v hv
  have hy0:y=0:=by
    funext j
    rcases j with ⟨p,q⟩
    fin_cases p
    · exact congrFun hv0 q
    · exact h1 q
  rw [←hyw,hy0,map_zero]

theorem moving_hankel_rank_ge_four (r:Fin 7→Fin 3→F)
    (hr:∀ v:Fin 3→F,(∀ j:Fin 7,dotProduct (r j) v=0)→v=0)
    (h5:Module.finrank F (movingHankel5 r).mulVecLin.ker=4) :
    4≤(movingHankel6 r).rank := by
  let J:=(movingHankel6 r).mulVecLin.ker
  let X:=J.map (shortToLong (F:=F) 0)
  let Y:=J.map (shortToLong (F:=F) 1)
  have hx:Module.finrank F X=Module.finrank F J:=
    (Submodule.equivMapOfInjective _ (shortToLong_injective 0) J).finrank_eq.symm
  have hy:Module.finrank F Y=Module.finrank F J:=
    (Submodule.equivMapOfInjective _ (shortToLong_injective 1) J).finrank_eq.symm
  have hle:X⊔Y≤(movingHankel5 r).mulVecLin.ker:=by
    apply sup_le
    · rintro w ⟨x,hx,rfl⟩
      exact shortToLong_hankel r 0 x hx
    · rintro w ⟨x,hx,rfl⟩
      exact shortToLong_hankel r 1 x hx
  have hdim:=Submodule.finrank_mono hle
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [show X⊓Y=⊥ from short_hankel_shift_disjoint r hr,finrank_bot,add_zero,hx,hy] at hd
  have hJ:Module.finrank F J≤2:=by omega
  have hh:=(movingHankel6 r).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hh
  change (movingHankel6 r).rank+Module.finrank F J=2*3 at hh
  omega

set_option pp.fullNames true
#print axioms shortToLong_injective
#print axioms shortToLong_hankel
#print axioms short_hankel_shift_disjoint
#print axioms moving_hankel_rank_ge_four
end M3Integration
