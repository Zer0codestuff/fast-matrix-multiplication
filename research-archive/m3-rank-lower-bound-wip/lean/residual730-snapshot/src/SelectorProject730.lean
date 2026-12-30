import ProjectedPairForbidden730
/-! Quotient-free double projection of a rank-one exterior selector.
This is the linear-algebra core of all exact-six selectable cases. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

def colProj730 (q:Fin 3→K) (j0:Fin 3):Mat3 (K:=K)→ₗ[K] Mat3 (K:=K) where
  toFun M:=fun j s=>crossCol q j0 j s M
  map_add' A B:=by ext j s;change crossCol q j0 j s (A+B)=crossCol q j0 j s A+crossCol q j0 j s B;simp [crossCol,Matrix.add_apply];ring
  map_smul' c A:=by ext j s;change crossCol q j0 j s (c•A)=c*crossCol q j0 j s A;simp [crossCol,Matrix.smul_apply,smul_eq_mul];ring

theorem colProj730_eq_zero (q:Fin 3→K) (j0:Fin 3) (hq:q j0≠0) (M:Mat3 (K:=K)):
    colProj730 q j0 M=0↔M∈pointBank q:=by
  constructor
  · intro he
    exact crossCol_zero_point q M j0 hq (fun j s=>congrFun (congrFun he j) s)
  · intro hm
    ext j s
    exact crossCol_point_zero q M hm j0 j s

theorem native_double_colProj730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p t:Fin 3→K) (j0 k0 j s:Fin 3):
    ∑ i,(T.alpha (Matrix.vecMulVec q p) i*crossCol q j0 j s (T.V i))•
      colProj730 t k0 (T.W i)=0:=by
  have he:=native_crossCol_zero h q p j0 j s
  have hh:=congrArg (colProj730 t k0) he
  rw [map_sum,map_zero] at hh
  simpa only [map_smul] using hh

theorem two_known_projected_terms730 {X:Type*} [AddCommGroup X] [Module K X]
    (x y z:Mat3 (K:=K)) (u v w:X)
    (hli:LinearIndependent K (![u,v]:Fin 2→X))
    (h:∀j s,x j s•u+y j s•v+z j s•w=0):
    ∃a b:K,x=a•z∧y=b•z:=by
  classical
  by_cases hz:z=0
  · have hx:x=0∧y=0:=by
      constructor
      · ext j s
        have hh:=h j s
        rw [hz,Matrix.zero_apply,zero_smul,add_zero] at hh
        have he:=Fintype.linearIndependent_iff.mp hli (![x j s,y j s]:Fin 2→K) (by rwa [Fin.sum_univ_two]) 0
        exact he
      · ext j s
        have hh:=h j s
        rw [hz,Matrix.zero_apply,zero_smul,add_zero] at hh
        have he:=Fintype.linearIndependent_iff.mp hli (![x j s,y j s]:Fin 2→K) (by rwa [Fin.sum_univ_two]) 1
        exact he
    exact ⟨0,0,by rw [hx.1,zero_smul],by rw [hx.2,zero_smul]⟩
  · obtain ⟨i,hi⟩:=Function.ne_iff.mp hz
    obtain ⟨k,hk⟩:=Function.ne_iff.mp hi
    have hk':z i k≠0:=hk
    let a:=x i k/z i k
    let b:=y i k/z i k
    have hw:w= -a•u-b•v:=by
      apply (smul_right_injective X hk')
      change z i k•w=z i k•((-a)•u-b•v)
      have hh:=h i k
      have hza:z i k*a=x i k:=by dsimp [a];rw [mul_comm,div_mul_cancel₀ _ hk']
      have hzb:z i k*b=y i k:=by dsimp [b];rw [mul_comm,div_mul_cancel₀ _ hk']
      rw [smul_sub,smul_smul,smul_smul,mul_neg,hza,hzb]
      have hneg:z i k•w= -(x i k•u+y i k•v):=eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh)
      rw [hneg,neg_add_rev,neg_smul,sub_eq_add_neg,add_comm]
    refine ⟨a,b,?_,?_⟩
    · ext j s
      have hh:=h j s
      rw [hw,smul_sub,smul_smul,smul_smul,mul_neg,neg_smul] at hh
      have he:(x j s-z j s*a)•u+(y j s-z j s*b)•v=0:=by
        rw [sub_smul,sub_smul]
        abel_nf at hh ⊢
        exact hh
      have hf:=Fintype.linearIndependent_iff.mp hli
        (![x j s-z j s*a,y j s-z j s*b]:Fin 2→K) (by rwa [Fin.sum_univ_two]) 0
      change x j s=a*z j s
      exact (sub_eq_zero.mp hf).trans (mul_comm _ _)
    · ext j s
      have hh:=h j s
      rw [hw,smul_sub,smul_smul,smul_smul,mul_neg,neg_smul] at hh
      have he:(x j s-z j s*a)•u+(y j s-z j s*b)•v=0:=by
        rw [sub_smul,sub_smul]
        abel_nf at hh ⊢
        exact hh
      have hf:=Fintype.linearIndependent_iff.mp hli
        (![x j s-z j s*a,y j s-z j s*b]:Fin 2→K) (by rwa [Fin.sum_univ_two]) 1
      change y j s=b*z j s
      exact (sub_eq_zero.mp hf).trans (mul_comm _ _)

theorem one_known_projected_term730 {X:Type*} [AddCommGroup X] [Module K X]
    (x y:Mat3 (K:=K)) (u v:X) (hx:x≠0) (hu:u≠0)
    (h:∀j s,x j s•u+y j s•v=0):
    ∃c:K,c≠0∧y=c•x:=by
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hx
  obtain ⟨s,hs⟩:=Function.ne_iff.mp hj
  have hs':x j s≠0:=hs
  have hy:y j s≠0:=by
    intro hz;have hh:=h j s;rw [hz,zero_smul,add_zero] at hh;exact smul_ne_zero hs' hu hh
  let c:=y j s/x j s
  have hc:c≠0:=div_ne_zero hy hs'
  have hv:v=(-(x j s/y j s))•u:=by
    apply (smul_right_injective X hy)
    change y j s•v=y j s•((-(x j s/y j s))•u)
    rw [smul_smul,mul_neg,mul_comm (y j s),div_mul_cancel₀ _ hy,neg_smul]
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h j s)
  refine ⟨c,hc,?_⟩
  ext i k
  have hh:=h i k
  rw [hv,smul_smul,←add_smul] at hh
  have he: x i k+y i k*(-(x j s/y j s))=0:=(smul_eq_zero.mp hh).resolve_right hu
  change y i k=c*x i k
  dsimp [c]
  apply (mul_left_cancel₀ hs')
  field_simp [hy,hs'] at he ⊢
  linear_combination -he

#print axioms colProj730_eq_zero
#print axioms native_double_colProj730
#print axioms two_known_projected_terms730
#print axioms one_known_projected_term730
end M3Low223
