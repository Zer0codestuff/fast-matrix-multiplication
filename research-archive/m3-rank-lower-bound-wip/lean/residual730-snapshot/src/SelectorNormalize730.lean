import PlaneSelectorDirection
import Chart730Core
/-! Normalize an arbitrary isolated exterior selector to the
literal held physical column at its old C label. Useful for exact5/6,
where existence of the selector is a separate alternative. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K]

theorem normalize_exterior_selector730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (a r qX:Fin 3→K) (ha:a≠0) (hr:r≠0) (hX:qX≠0)
    (I₀:Finset (Fin 21)) (hI₀:∀i∈I₀,wRow T r i=0)
    (X:Fin 21) (hj:X∈activeSlice T (Matrix.vecMulVec a r))
    (hV:T.V X=Matrix.vecMulVec qX r)
    (q p:Fin 3→K) (hq:q≠0) (hp:p≠0) (hα:T.alpha (Matrix.vecMulVec q p) X=1)
    (hs:∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec q p) i=0):
    ∃p':Fin 3→K,p'≠0∧T.alpha (Matrix.vecMulVec qX p') X=1∧
      ∀i∉I₀,i≠X→T.alpha (Matrix.vecMulVec qX p') i=0:=by
  classical
  have hγ:T.gamma (Matrix.vecMulVec a r) X≠0:=by simpa [activeSlice] using hj
  have hs' (i:Fin 21) (hi:i≠X):T.gamma (Matrix.vecMulVec a r) i*
      T.alpha (Matrix.vecMulVec q p) i=0:=by
    by_cases hmem:i∈I₀
    · rw [gamma_outer_wRow,hI₀ i hmem,zero_dotProduct,zero_mul]
    · rw [hs i hmem hi,mul_zero]
  obtain ⟨z,hz,hqeq⟩:=isolated_selector_column h a r q p qX ha hr hq hX X hγ
    (by rw [hα];exact one_ne_zero) hV hs'
  have he:Matrix.vecMulVec qX (z•p)=Matrix.vecMulVec q p:=by
    rw [hqeq]
    ext i j;simp [Matrix.vecMulVec_apply,mul_left_comm,mul_assoc,mul_comm]
  exact ⟨z•p,smul_ne_zero hz hp,by rwa [he],by intro i hi hne;rw [he];exact hs i hi hne⟩

#print axioms normalize_exterior_selector730
end M3Low223
