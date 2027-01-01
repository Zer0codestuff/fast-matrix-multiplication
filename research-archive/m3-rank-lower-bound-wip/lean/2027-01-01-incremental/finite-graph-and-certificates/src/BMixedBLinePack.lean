import BMixedBClassPack
import BZeroAlgebraPack


/- SOURCE R09MixedBLine.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
def mixedBRays (p q:K):Fin 5→Test6 K:=![![0,0,0,1,0,q-1],![1,0,0,-(p-1),0,0],
  ![0,1,1,0,0,0],![0,p,p-1,0,0,0],![0,0,0,1,1,q]]
def mixedBCoords (p:K):Test6 K→ₗ[K](Fin 5→K) where
  toFun x:=![x 3+(p-1)*x 0-x 4,x 0,p*x 2-(p-1)*x 1,x 1-x 2,x 4]
  map_add' x y:=by funext i;fin_cases i <;>simp [Pi.add_apply] <;>ring
  map_smul' lam x:=by funext i;fin_cases i <;>simp [Pi.smul_apply,smul_eq_mul] <;>ring

theorem mixedBCoords_ray (p q:K) (i:Fin 5):mixedBCoords p (mixedBRays p q i)=Pi.single i (1:K):=by
  funext j;fin_cases i <;>fin_cases j <;>simp [mixedBCoords,mixedBRays,Pi.single_apply] <;>ring

theorem mixedB_class_ray (p q:K) (hp:p≠0) (x:Test6 K)
    (h:MixedBRankClass p q (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)):
    ∃i:Fin 5,∃lam:K,x=lam•mixedBRays p q i:=by
  rcases h with h|h|h|h|h
  · obtain ⟨h0,h1,h2,h4,h5⟩:=h
    refine ⟨0,x 3,?_⟩
    funext j;fin_cases j <;>simp [mixedBRays,Pi.smul_apply,smul_eq_mul,h0,h1,h2,h4,h5,mul_comm]
  · obtain ⟨h1,h2,h3,h4,h5⟩:=h
    refine ⟨1,x 0,?_⟩
    funext j;fin_cases j <;>simp [mixedBRays,Pi.smul_apply,smul_eq_mul,h1,h2,h3,h4,h5,mul_comm]
  · obtain ⟨h0,h2,h3,h4,h5⟩:=h
    refine ⟨2,x 1,?_⟩
    funext j;fin_cases j <;>simp [mixedBRays,Pi.smul_apply,smul_eq_mul,h0,h2,h3,h4,h5]
  · obtain ⟨h0,h2,h3,h4,h5⟩:=h
    refine ⟨3,x 1/p,?_⟩
    funext j;fin_cases j <;>simp [mixedBRays,Pi.smul_apply,smul_eq_mul,h0,h3,h4,h5,hp]
    field_simp [hp]
    linear_combination h2
  · obtain ⟨h0,h1,h2,h3,h5⟩:=h
    refine ⟨4,x 4,?_⟩
    funext j;fin_cases j <;>simp [mixedBRays,Pi.smul_apply,smul_eq_mul,h0,h1,h2,h3,h5,mul_comm]

/-- Five independent projective rays admit no three collinear distinct
rank-two tests. This uses explicit coordinate extraction, not any
characteristic-sensitive root count. -/
theorem mixedB_no_three_collinear (p q:K) (hp:p≠0) (x y:Test6 K)
    (hX:MixedBRankClass p q (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    (hY:MixedBRankClass p q (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))
    (hZ:MixedBRankClass p q ((x+y) 0) ((x+y) 1) ((x+y) 2) ((x+y) 3) ((x+y) 4) ((x+y) 5))
    (hx:x≠0) (hy:y≠0) (hind:∀lam:K,y≠lam•x):False:=by
  obtain ⟨i,a,hxa⟩:=mixedB_class_ray p q hp x hX
  obtain ⟨j,b,hyb⟩:=mixedB_class_ray p q hp y hY
  obtain ⟨k,c,hzc⟩:=mixedB_class_ray p q hp (x+y) hZ
  have ha:a≠0:=by intro he;exact hx (by simp [hxa,he])
  have hb:b≠0:=by intro he;exact hy (by simp [hyb,he])
  have hij:i≠j:=by
    intro he;subst j
    apply hind (b/a)
    rw [hxa,hyb,smul_smul]
    congr 1
    field_simp [ha]
  have hsum: a•Pi.single i (1:K)+b•Pi.single j (1:K)=c•Pi.single k (1:K):=by
    have hh:=congrArg (mixedBCoords p) hzc
    simpa [map_add,map_smul,hxa,hyb,mixedBCoords_ray] using hh
  by_cases hik:i=k
  · subst k
    have hh:=congrFun hsum j
    simp [Pi.add_apply,Pi.smul_apply,Pi.single_apply,hij,hij.symm] at hh
    exact hb hh
  · have hh:=congrFun hsum i
    simp [Pi.add_apply,Pi.smul_apply,Pi.single_apply,hij,hij.symm,hik,Ne.symm hik] at hh
    exact ha hh
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedB_no_three_collinear
