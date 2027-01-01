import HankelFourMatchedBank
import RationalHankelPencilChain
import QuadraticNormalGuard

/-! A rank-one short Hankel kernel vector would give a projective
line of rank-one long normals by shifting its two scalar coefficients.
The response determinant guard excludes this in every characteristic. -/
noncomputable section
namespace M3Integration
open Classical Module M3Atoms
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

def shortRuling (a:Fin 2→F) (v:Fin 3→F):Fin 2×Fin 3→F:=fun j=>a j.1*v j.2

def shortAxis (a:Fin 2→F) (k:Fin 2):Fin 3→F:=
  if k=0 then ![a 0,a 1,0] else ![0,a 0,a 1]

theorem shifted_short_ruling (a:Fin 2→F) (v:Fin 3→F) (k:Fin 2):
    shortToLong (F:=F) k (shortRuling a v)=movingRulingVector (shortAxis a k) v := by
  funext j
  rcases j with ⟨p,q⟩
  fin_cases k <;> fin_cases p <;> simp [shortToLong,shortRuling,shortAxis,movingRulingVector]

theorem shifted_short_axis_nonzero (a:Fin 2→F) (ha:a≠0) (t:F):
    shortAxis a 0+t • shortAxis a 1≠0 := by
  intro hz
  have h0:=congrFun hz 0
  have h1:=congrFun hz 1
  have ha0:a 0=0:=by simpa [shortAxis,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using h0
  have ha1:a 1=0:=by simpa [shortAxis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ha0] using h1
  exact ha (funext fun i=>by fin_cases i <;> assumption)

theorem shifted_short_axis_one_nonzero (a:Fin 2→F) (ha:a≠0):shortAxis a 1≠0 := by
  intro hz
  have h0:=congrFun hz 1
  have h1:=congrFun hz 2
  apply ha
  funext i
  fin_cases i
  · simpa [shortAxis] using h0
  · simpa [shortAxis] using h1

theorem short_hankel_no_ruling [IsAlgClosed F] (r:Fin 7→Fin 3→F)
    (D:(movingHankel5 r).mulVecLin.ker→ₗ[F]Matrix (Fin 2) (Fin 2) F)
    (hdet:∀ u v:Fin 3→F,u≠0→v≠0→∀ h: movingRulingVector u v∈(movingHankel5 r).mulVecLin.ker,
      (D ⟨movingRulingVector u v,h⟩).det≠0)
    (a:Fin 2→F) (v:Fin 3→F) (ha:a≠0) (hv:v≠0):
    shortRuling a v∉(movingHankel6 r).mulVecLin.ker := by
  intro hx
  let H:=(movingHankel5 r).mulVecLin.ker
  have hm(k:Fin 2):movingRulingVector (shortAxis a k) v∈H:=by
    rw [←shifted_short_ruling]
    exact shortToLong_hankel r k _ hx
  let w(k:Fin 2):H:=⟨movingRulingVector (shortAxis a k) v,hm k⟩
  have h1:(D (w 1)).det≠0:=hdet _ v (shifted_short_axis_one_nonzero a ha) hv (hm 1)
  obtain ⟨t,ht⟩:=determinant_pencil_has_root (D (w 0)) (D (w 1)) h1
  have he:(w 0+t • w 1).val=movingRulingVector (shortAxis a 0+t • shortAxis a 1) v:=by
    change movingRulingVector (shortAxis a 0) v+t • movingRulingVector (shortAxis a 1) v=_
    rw [moving_ruling_add,moving_ruling_smul]
  have hh:=hdet _ v (shifted_short_axis_nonzero a ha t) hv (he ▸ (w 0+t • w 1).property)
  have hEq: (⟨movingRulingVector (shortAxis a 0+t • shortAxis a 1) v,he ▸ (w 0+t • w 1).property⟩:H)=w 0+t • w 1:=Subtype.ext he.symm
  rw [hEq,map_add,map_smul] at hh
  exact hh ht

def shortRow (r:Fin 7→Fin 3→F) (k:Fin 2):
    (movingHankel6 r).mulVecLin.ker→ₗ[F](Fin 3→F) where
  toFun x:=fun j=>x.val (k,j)
  map_add' x y:=rfl
  map_smul' c x:=rfl

theorem pure_short_rows_injective (r:Fin 7→Fin 3→F)
    (hNo:∀a:Fin 2→F,∀v:Fin 3→F,a≠0→v≠0→shortRuling a v∉(movingHankel6 r).mulVecLin.ker):
    ∀ x y:F,x≠0∨y≠0→Function.Injective (x • shortRow r 0+y • shortRow r 1) := by
  intro x y hxy
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro z hz
  have hh:=LinearMap.mem_ker.mp hz
  have hCell(j:Fin 3):x*z.val (0,j)+y*z.val (1,j)=0:=congrFun hh j
  by_cases hy:y=0
  · have hx:=hxy.resolve_right (fun h=>h hy)
    have h0(j:Fin 3):z.val (0,j)=0:=by simpa [hy,hx] using hCell j
    let v:=shortRow r 1 z
    have he:shortRuling (![0,1]:Fin 2→F) v=z.val:=by
      funext j
      rcases j with ⟨p,q⟩
      fin_cases p <;> simp [shortRuling,v,h0,shortRow]
    by_cases hv:v=0
    · apply Subtype.ext
      rw [←he,hv]
      funext j;simp [shortRuling]
    · exact False.elim (hNo _ v (by intro h;have hh:=congrFun h 1;simp at hh) hv (he.symm ▸ z.property))
  · let v:=shortRow r 0 z
    let a:Fin 2→F:=![1,-x/y]
    have he:shortRuling a v=z.val:=by
      funext j
      rcases j with ⟨p,q⟩
      fin_cases p
      · simp [shortRuling,a,v,shortRow]
      · change (-x/y)*z.val (0,q)=z.val (1,q)
        apply mul_right_cancel₀ hy
        field_simp [hy]
        linear_combination -(hCell q)
    by_cases hv:v=0
    · apply Subtype.ext
      rw [←he,hv]
      funext j;simp [shortRuling]
    · exact False.elim (hNo a v (by intro h;have hh:=congrFun h 0;simp [a] at hh) hv (he.symm ▸ z.property))

set_option pp.fullNames true
#print axioms shifted_short_ruling
#print axioms shifted_short_axis_nonzero
#print axioms shifted_short_axis_one_nonzero
#print axioms short_hankel_no_ruling
#print axioms pure_short_rows_injective
end M3Integration
