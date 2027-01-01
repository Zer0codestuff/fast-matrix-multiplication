import MovingHankelFibre

/-! Homogeneous root factor for a quadratic Veronese direction,
including the point at infinity. -/
noncomputable section
namespace M3Integration
open Classical
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def homogeneousRootFactor (s t:F):(Fin 2×Fin 3→F)→ₗ[F](Fin 3×Fin 3→F):=
  s • shortToLong 1-t • shortToLong 0

def evalLongHom (s t:F):(Fin 3×Fin 3→F)→ₗ[F](Fin 3→F) where
  toFun x q:=s^2*x (0,q)+s*t*x (1,q)+t^2*x (2,q)
  map_add' x y:=by funext q;change _=_;simp;ring
  map_smul' c x:=by funext q;change _=_;simp;ring

theorem homogeneousRootFactor_cells (s t:F) (x:Fin 2×Fin 3→F) (q:Fin 3):
    homogeneousRootFactor s t x (0,q)= -t*x (0,q)∧
    homogeneousRootFactor s t x (1,q)=s*x (0,q)-t*x (1,q)∧
    homogeneousRootFactor s t x (2,q)=s*x (1,q) := by
  simp [homogeneousRootFactor,shortToLong,Pi.smul_apply,smul_eq_mul]

theorem homogeneousRootFactor_injective (s t:F) (hn:s≠0∨t≠0):
    Function.Injective (homogeneousRootFactor s t) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have he:=LinearMap.mem_ker.mp hx
  have h0(q:Fin 3): -t*x (0,q)=0:=by
    rw [←(homogeneousRootFactor_cells s t x q).1,he];rfl
  have h1(q:Fin 3): s*x (0,q)-t*x (1,q)=0:=by
    rw [←(homogeneousRootFactor_cells s t x q).2.1,he];rfl
  have h2(q:Fin 3): s*x (1,q)=0:=by
    rw [←(homogeneousRootFactor_cells s t x q).2.2,he];rfl
  have hx0(q:Fin 3):x (0,q)=0:=by
    by_cases hs:s=0
    · have ht:t≠0:=hn.resolve_left (fun hn=>hn hs)
      exact (mul_eq_zero.mp (h0 q)).resolve_left (neg_ne_zero.mpr ht)
    · have hq: x (1,q)=0:=(mul_eq_zero.mp (h2 q)).resolve_left hs
      have hh:=h1 q
      rw [hq,mul_zero,sub_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hs
  have hx1(q:Fin 3):x (1,q)=0:=by
    by_cases hs:s=0
    · have ht:t≠0:=hn.resolve_left (fun hn=>hn hs)
      have hh:=h1 q
      rw [hs,zero_mul,zero_sub,neg_eq_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left ht
    · exact (mul_eq_zero.mp (h2 q)).resolve_left hs
  funext j
  rcases j with ⟨p,q⟩
  fin_cases p
  · exact hx0 q
  · exact hx1 q

theorem homogeneousRootFactor_range_eq_ker (s t:F) (hn:s≠0∨t≠0):
    (homogeneousRootFactor s t).range=(evalLongHom s t).ker := by
  apply le_antisymm
  · rintro w ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext q
    change s^2*homogeneousRootFactor s t x (0,q)+
      s*t*homogeneousRootFactor s t x (1,q)+t^2*homogeneousRootFactor s t x (2,q)=0
    rw [(homogeneousRootFactor_cells s t x q).1,(homogeneousRootFactor_cells s t x q).2.1,
      (homogeneousRootFactor_cells s t x q).2.2]
    ring
  · intro w hw
    by_cases hs:s=0
    · have ht:t≠0:=hn.resolve_left (fun hn=>hn hs)
      let x:Fin 2×Fin 3→F:=fun j=>if j.1=0 then -w (0,j.2)/t else -w (1,j.2)/t
      refine ⟨x,?_⟩
      funext j
      rcases j with ⟨p,q⟩
      have hh:=congrFun (LinearMap.mem_ker.mp hw) q
      change s^2*w (0,q)+s*t*w (1,q)+t^2*w (2,q)=0 at hh
      have hh':t^2*w (2,q)=0:=by simpa only [hs,zero_pow (by decide:2≠0),zero_mul,zero_add] using hh
      have hw2:w (2,q)=0:=(mul_eq_zero.mp hh').resolve_left (pow_ne_zero 2 ht)
      fin_cases p
      · change homogeneousRootFactor s t x (0,q)=w (0,q)
        rw [(homogeneousRootFactor_cells s t x q).1]
        simp [x]
        field_simp
      · change homogeneousRootFactor s t x (1,q)=w (1,q)
        rw [(homogeneousRootFactor_cells s t x q).2.1]
        simp [x,hs]
        field_simp
      · change homogeneousRootFactor s t x (2,q)=w (2,q)
        rw [(homogeneousRootFactor_cells s t x q).2.2,hs,zero_mul,hw2]
    · let x:Fin 2×Fin 3→F:=fun j=>if j.1=0 then
        (w (1,j.2)+t*(w (2,j.2)/s))/s else w (2,j.2)/s
      refine ⟨x,?_⟩
      funext j
      rcases j with ⟨p,q⟩
      have hh:=congrFun (LinearMap.mem_ker.mp hw) q
      change s^2*w (0,q)+s*t*w (1,q)+t^2*w (2,q)=0 at hh
      fin_cases p
      · change homogeneousRootFactor s t x (0,q)=w (0,q)
        rw [(homogeneousRootFactor_cells s t x q).1]
        simp [x]
        field_simp
        linear_combination -hh
      · change homogeneousRootFactor s t x (1,q)=w (1,q)
        rw [(homogeneousRootFactor_cells s t x q).2.1]
        simp [x]
        field_simp
        ring
      · change homogeneousRootFactor s t x (2,q)=w (2,q)
        rw [(homogeneousRootFactor_cells s t x q).2.2]
        simp [x]
        field_simp

theorem homogeneousRootFactor_hankel (r:Fin 7→Fin 3→F) (s t:F)
    (x:Fin 2×Fin 3→F) (k:Fin 5):
    (movingHankel5 r).mulVec (homogeneousRootFactor s t x) k=
    s*(movingHankel6 r).mulVec x ⟨k.val+1,by omega⟩-
      t*(movingHankel6 r).mulVec x (Fin.castLE (by decide:5≤6) k) := by
  change ((movingHankel5 r).mulVecLin (homogeneousRootFactor s t x)) k=_
  rw [homogeneousRootFactor,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_sub,map_smul,map_smul,
    Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  change s*(movingHankel5 r).mulVec (shortToLong 1 x) k-
    t*(movingHankel5 r).mulVec (shortToLong 0 x) k=_
  rw [shortToLong_hankel_eval,shortToLong_hankel_eval]
  rfl

set_option pp.fullNames true
#print axioms homogeneousRootFactor_cells
#print axioms homogeneousRootFactor_injective
#print axioms homogeneousRootFactor_range_eq_ker
#print axioms homogeneousRootFactor_hankel
end M3Integration
