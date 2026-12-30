import SelectorNormalize730
import Chart730Incidence
/-! Full support-three impossibility at the two relevant old solos:
a new C atom may not contain an A-only/B-only assigned label. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem PU_selector_not_atom730 {T:Tape730 (K:=K)} {b:(Fin 3→K)} (C:Station730 T b)
    (q p:(Fin 3→K)) (hq:q≠0) (hp:p≠0)
    (hX:T.reverse.alpha (Matrix.vecMulVec q p) 6=1):
    (activeSlice T.reverse.rotate (Matrix.vecMulVec q p)).card≠3:=by
  intro hh
  have he:activeSlice T.reverse.rotate (Matrix.vecMulVec q p)=activeSlice T (Matrix.vecMulVec p q):=
    activeSlice_reverse_rotate_outer T p q
  have hA:CAtom T (activeSlice T (Matrix.vecMulVec p q)):=⟨by rwa [←he],p,q,hp,hq,rfl⟩
  have hm:6∈activeSlice T.reverse.rotate (Matrix.vecMulVec q p):=by
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    change T.reverse.alpha (Matrix.vecMulVec q p) 6≠0
    rw [hX];exact one_ne_zero
  rw [he] at hm
  rcases C.allC _ hA with he|he|he
  · rw [he] at hm;exact (by decide:6∉C0set) hm
  · rw [he] at hm;exact (by decide:6∉C1set) hm
  · rw [he] at hm;exact (by decide:6∉C2set) hm

theorem PV_selector_not_atom730 {T:Tape730 (K:=K)} {b:(Fin 3→K)} (C:Station730 T b)
    (q p:(Fin 3→K)) (hq:q≠0) (hp:p≠0)
    (hX:T.rotate.rotate.alpha (Matrix.vecMulVec q p) 8=1):
    (activeSlice T (Matrix.vecMulVec q p)).card≠3:=by
  intro hh
  have hA:CAtom T (activeSlice T (Matrix.vecMulVec q p)):=⟨hh,q,p,hq,hp,rfl⟩
  have hm:8∈activeSlice T (Matrix.vecMulVec q p):=by
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    change T.rotate.rotate.alpha (Matrix.vecMulVec q p) 8≠0
    rw [hX];exact one_ne_zero
  rcases C.allC _ hA with he|he|he
  · rw [he] at hm;exact (by decide:8∉C0set) hm
  · rw [he] at hm;exact (by decide:8∉C1set) hm
  · rw [he] at hm;exact (by decide:8∉C2set) hm

#print axioms PU_selector_not_atom730
#print axioms PV_selector_not_atom730
end M3Low223
