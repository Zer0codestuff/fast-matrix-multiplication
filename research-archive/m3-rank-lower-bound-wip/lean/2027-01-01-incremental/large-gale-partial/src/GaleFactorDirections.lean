import TwoTrianglePureTopCap

/-! Projectively equal nonzero Gale columns give the same physical
top and star directions for each incoming rank-one product. This
argument uses only code containment and rank-one factor
proportionality, so it also applies when an incoming rank is two. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {I:Type*} [Fintype I] [DecidableEq I]

def pairWord (u v:I→Fin 2→K) (p q:Fin 2):I→K:=fun i=>u i p*v i q

theorem pairWord_factor_ratio (H:Submodule K (I→K)) (J:Finset I) (lam:{i // i∈J}→K)
    (hH:H.map (restrictWord J)=K∙lam) (u v:I→Fin 2→K)
    (hcode:∀p q,pairWord u v p q∈H) (i j:{i // i∈J}) (p q:Fin 2):
    lam j*(u i p*v i q)=lam i*(u j p*v j q):=by
  have hm:restrictWord J (pairWord u v p q)∈K∙lam:=by
    rw [←hH]
    exact ⟨pairWord u v p q,hcode p q,rfl⟩
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hm
  have hi:u i p*v i q=c*lam i:=by simpa [restrictWord,pairWord,Pi.smul_apply,smul_eq_mul] using (congrFun hc i).symm
  have hj:u j p*v j q=c*lam j:=by simpa [restrictWord,pairWord,Pi.smul_apply,smul_eq_mul] using (congrFun hc j).symm
  rw [hi,hj];ring

theorem pair_same_directions (H:Submodule K (I→K)) (J:Finset I) (lam:{i // i∈J}→K)
    (hH:H.map (restrictWord J)=K∙lam) (hlam:∀i,lam i≠0) (u v:I→Fin 2→K)
    (hcode:∀p q,pairWord u v p q∈H) (i j:{i // i∈J})
    (hu:u j≠0) (hv:v j≠0):u i∈K∙u j∧v i∈K∙v j:=by
  obtain ⟨p,hp⟩:=Function.ne_iff.mp hu
  obtain ⟨q,hq⟩:=Function.ne_iff.mp hv
  change u j p≠0 at hp
  change v j q≠0 at hq
  have hh:=pairWord_factor_ratio H J lam hH u v hcode i j p q
  have hprod:u i p*v i q≠0:=by
    intro hz;rw [hz,mul_zero] at hh
    exact mul_ne_zero (hlam i) (mul_ne_zero hp hq) hh.symm
  have hp':u i p≠0:=fun he=>hprod (by rw [he,zero_mul])
  have hq':v i q≠0:=fun he=>hprod (by rw [he,mul_zero])
  constructor
  · refine Submodule.mem_span_singleton.mpr ⟨lam i*v j q/(lam j*v i q),?_⟩
    funext a
    change (lam i*v j q/(lam j*v i q))*u j a=u i a
    have he:=pairWord_factor_ratio H J lam hH u v hcode i j a q
    field_simp [hlam j,hq']
    linear_combination -he
  · refine Submodule.mem_span_singleton.mpr ⟨lam i*u j p/(lam j*u i p),?_⟩
    funext b
    change (lam i*u j p/(lam j*u i p))*v j b=v i b
    have he:=pairWord_factor_ratio H J lam hH u v hcode i j p b
    field_simp [hlam j,hp']
    linear_combination -he

#print axioms pairWord_factor_ratio
#print axioms pair_same_directions
end M3TwoTriangle
