import HinvProjectedBankKernel
import NativeNormalResponse

/-! Zero response on a two-dimensional short-kernel pencil is
incompatible with an off-conic evaluated label. In the rational
source field, that label forces a fixed image plane. A nonzero
normal sending all columns into that plane then violates the exact
native sandwich. -/
noncomputable section
namespace M3Integration
open Classical Module
open scoped Matrix BigOperators
open M3Foundation M3Native M3Conductor
variable {F I:Type*} [Field F] [Fintype I] [DecidableEq I]

theorem native_sandwich_nonzero_on_source
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (eta:Fin 3→F) (heta:eta≠0) (X:MatThree F) (hX:X≠0):
    ∃i,(T.V i*X*T.U i).mulVec eta≠0 := by
  by_contra hn
  push Not at hn
  obtain ⟨r,hr⟩:=M3Pointcap.exists_nonzero_coord heta
  have he:∑i,((T.V i*X*T.U i).mulVec eta r) • T.W i=eta r • X:=by
    calc
      _ = ∑q:Fin 3,eta q • (∑i,(T.V i*X*T.U i) r q • T.W i):=by
        ext s p
        simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q hq
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _:=by
        simp_rw [native_sandwich T h X]
        rw [Finset.sum_eq_single r]
        · simp
        · intro q hq hqr
          simp [hqr]
        · simp
  have hz:eta r • X=0:=by
    rw [←he]
    have hb:∀i,(T.V i*X*T.U i).mulVec eta r=0:=fun i=>congrFun (hn i) r
    simp [hb]
  exact hX ((smul_eq_zero.mp hz).resolve_left hr)

variable {K:Type*} [Field K] [IsAlgClosed K]

theorem fixed_plane_source_intersection_zero
    (H:MatThree K) (hH:H.det=0) (c:Fin 3→SourceField K)
    (z:SourceField K)
    (hz:(H.map (sourceEmbedding K)).mulVec c=z • symbolicSource K):z=0 := by
  by_contra hn
  exact (symbolic_matrix_image_full H c z hn hz) hH

/-- The selected fixed rank-one literal V has a two-dimensional
kernel. If an off-conic evaluation makes the pencil map onto H0,
then V kills H0 and the plane is precisely that scalar-extended
fixed kernel. No incidence geometry is needed. -/
theorem generic_projected_kills_fixed_plane_terminal
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (H:MatThree K) (hH:H.det=0) (X:MatThree (SourceField K)) (hX:X≠0)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hIm:∀i,∃c:Fin 3→SourceField K,
      X.mulVec ((symbolicTape T).U i |>.mulVec (symbolicSource K))=(H.map (sourceEmbedding K)).mulVec c)
    (hproj:∀i,probeLin probe (((symbolicTape T).V i*X*(symbolicTape T).U i).mulVec (symbolicSource K))=0):False := by
  obtain ⟨i,hi⟩:=native_sandwich_nonzero_on_source (symbolicTape T) (symbolicTape_exact h)
    (symbolicSource K) (symbolicSource_ne_zero K) X hX
  let w:=((symbolicTape T).V i*X*(symbolicTape T).U i).mulVec (symbolicSource K)
  have hw:w∈(probeLin probe).ker:=LinearMap.mem_ker.mpr (hproj i)
  rw [probeLin_ker_eq_line _ (symbolicSource_ne_zero K) probe hp he] at hw
  obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp hw
  obtain ⟨c,hc⟩:=hIm i
  have hh:((T.V i*H).map (sourceEmbedding K)).mulVec c=z • symbolicSource K:=by
    rw [Matrix.map_mul,←Matrix.mulVec_mulVec,←hc]
    change ((symbolicTape T).V i).mulVec (X.mulVec (((symbolicTape T).U i).mulVec (symbolicSource K)))=z • symbolicSource K
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact hz.symm
  have hsing:(T.V i*H).det=0:=by rw [Matrix.det_mul,hH,mul_zero]
  have hz0:=fixed_plane_source_intersection_zero (T.V i*H) hsing c z hh
  have hw0:w=0:=by rw [←show z • symbolicSource K=w from hz,hz0,zero_smul]
  exact hi hw0

set_option pp.fullNames true
#print axioms native_sandwich_nonzero_on_source
#print axioms fixed_plane_source_intersection_zero
#print axioms generic_projected_kills_fixed_plane_terminal
end M3Integration
