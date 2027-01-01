import H5ExtraUQuotient
import SymbolicGroupLowHigh

/-! Literal non-low U remains non-outer after every field
extension. Reflection uses just one nonzero entry and the
vanishing of all 2×2 minors. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {K L I:Type*} [Field K] [IsAlgClosed K] [Field L] [Fintype I] [DecidableEq I]

theorem literal_outer_reflect_extension
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (i:I) (hU:T.U i≠0)
    (e:K→+*L) (a b:Fin 3→L) (he:(T.U i).map e=Matrix.vecMulVec a b):
    literalLowU T i := by
  let U:=T.U i
  obtain ⟨p,q,hpq⟩:∃p q:Fin 3,U p q≠0:=by
    by_contra! h
    exact hU (Matrix.ext h)
  let c:Fin 3→K:=U.col q
  have hc:c≠0:=by intro hz;exact hpq (congrFun hz p)
  refine ⟨c,hc,?_⟩
  intro j
  refine Submodule.mem_span_singleton.mpr ⟨U p j/U p q,?_⟩
  funext k
  change (U p j/U p q)*U k q=U k j
  have hminor:U p j*U k q=U k j*U p q:=by
    apply e.injective
    simp only [map_mul]
    have h(p q:Fin 3):e (U p q)=a p*b q:=congrFun (congrFun he p) q
    rw [h,h,h,h]
    ring
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hpq).mpr hminor

set_option pp.fullNames true
#print axioms literal_outer_reflect_extension
end M3Integration
