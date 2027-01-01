import FrobNormalDual
import NativeRowCaps

/-! Literal one-dimensional defect on a regular conic fibre. A
projecting label is forced into a fixed physical column pointbank,
whereas all regular labels have the computed physical row line. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor Module
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem regular_projecting_literal_column
    (E E':Submodule K (MatThree K)) (hEE':E≤E')
    (Z:MatThree K) (hZ:Z∉E)
    (a r ell:Fin 3→K) (ha:a≠0) (hr:r≠0) (hell:ell≠0)
    (V:MatThree K) (k:K) (hk:k≠0)
    (hf:∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)-((k*ell q) • Z)∈E)
    (hV:∀ q:Fin 3,Matrix.vecMulVec a (fun s=>V q s)∈E')
    (hline:∀ s:Fin 3→K,Matrix.vecMulVec a s∈E'→s∈K∙r) :
    ∃ c:Fin 3→K,V=Matrix.vecMulVec ell c := by
  obtain ⟨q0,hq0⟩:=M3Pointcap.exists_nonzero_coord hell
  have hn:Matrix.vecMulVec a (fun s=>V q0 s)∉E := by
    intro he
    have hh:=E.sub_mem he (hf q0)
    rw [sub_sub_cancel] at hh
    exact hZ ((E.smul_mem_iff (mul_ne_zero hk hq0)).mp hh)
  have hno(s:Fin 3→K)(hs:Matrix.vecMulVec a s∈E):s=0 := by
    by_contra hn0
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hline s (hEE' hs))
    have hc0:c≠0:=by intro he;rw [he,zero_smul] at hc;exact hn0 hc.symm
    have hR:Matrix.vecMulVec a r∈E := by
      have hh:Matrix.vecMulVec a s=c • Matrix.vecMulVec a r:=by rw [←hc,Matrix.vecMulVec_smul]
      rw [hh] at hs
      exact (E.smul_mem_iff hc0).mp hs
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (hline _ (hV q0))
    apply hn
    rw [←hd,Matrix.vecMulVec_smul]
    exact E.smul_mem d hR
  let c:Fin 3→K:=(ell q0)⁻¹ • (fun s=>V q0 s)
  refine ⟨c,?_⟩
  ext q s
  let row:Fin 3→K:=fun s=>ell q0*V q s-ell q*V q0 s
  have hrow:Matrix.vecMulVec a row∈E := by
    have hh:=E.sub_mem (E.smul_mem (ell q0) (hf q)) (E.smul_mem (ell q) (hf q0))
    have he:ell q0 • (Matrix.vecMulVec a (fun s=>V q s)-(k*ell q) • Z)-
        ell q • (Matrix.vecMulVec a (fun s=>V q0 s)-(k*ell q0) • Z)=Matrix.vecMulVec a row := by
      ext p r
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,row,smul_eq_mul]
      ring
    exact he ▸ hh
  have hz:=congrFun (hno row hrow) s
  change ell q0*V q s-ell q*V q0 s=0 at hz
  change V q s=ell q*((ell q0)⁻¹*V q0 s)
  apply (mul_left_cancel₀ hq0)
  -- Cancel the original nonzero scalar, with the row equality.
  field_simp [hq0]
  exact sub_eq_zero.mp hz

theorem regular_conic_rowline
    (E':Submodule K (MatThree K)) (a:Fin 3→K)
    (N:Fin 3→MatThree K) (hN:∀ j,N j∈frobNormalBank E')
    (M:MatThree K) (hM:∀ j p,M j p=(N j).transpose.mulVec a p)
    (r:Fin 3→K) (hker:M.mulVecLin.ker=K∙r) :
    ∀ s:Fin 3→K,Matrix.vecMulVec a s∈E'→s∈K∙r := by
  intro s hs
  rw [←hker]
  apply LinearMap.mem_ker.mpr
  funext j
  have hh:= (mem_frobNormalBank_iff E' (N j)).mp (hN j) _ hs
  rw [frobToDual_apply] at hh
  change (∑ p:Fin 3,M j p*s p)=0
  simp_rw [hM,Matrix.mulVec,Matrix.transpose_apply,dotProduct]
  simp only [Matrix.vecMulVec_apply] at hh
  rw [Finset.sum_comm] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  ring

set_option pp.fullNames true
#print axioms regular_projecting_literal_column
#print axioms regular_conic_rowline
end M3Integration
