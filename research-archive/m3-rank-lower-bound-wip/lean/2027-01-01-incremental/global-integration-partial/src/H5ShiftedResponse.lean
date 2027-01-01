import SymbolicH5RawSetup
import H5FixedKernelFromOffConic
import SymbolicNoQuadratic

/-! The two short shifts evaluate to consecutive linear combinations
of the independent physical rows u,v. Vanishing of every projected
response on these two shifts forces a fixed image plane through an
off-conic label, contradicting the native sandwich. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms M3NoConic
open scoped Matrix BigOperators
variable {F:Type*} [Field F]

theorem shifted_short_eval_general (G:MatThree F) (x:Fin 2×Fin 3→F) (a:Fin 3→F) (j:Fin 2):
    (longPhysicalLin G (shortToLong j x)).mulVec a=
      (G.mulVec a) (Fin.castLE (by decide:2≤3) j) • (fun s=>x (0,s))+
      (G.mulVec a) ⟨j.val+1,by omega⟩ • (fun s=>x (1,s)) := by
  change ((Matrix.of fun s p=>shortToLong j x (p,s))*G).mulVec a=_
  rw [←Matrix.mulVec_mulVec]
  funext s
  fin_cases j <;> simp [shortToLong,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm] <;> first | exact Or.inl (mul_comm _ _) | ring

variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem rationalRowGauge_mulVec_symm
    (A:(Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K))
    (x:Fin 3→SourceField K): (rationalRowGauge A).mulVec x=A.symm x:=by
  funext q
  exact RationalConic.gaugeDualRows_apply A x q

def h5ShiftedNormal {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r) (j:Fin 2):MatThree (SourceField K):=
  longPhysicalLin (rationalRowGauge S.A) (shortToLong j D.x.val)

theorem h5_shift_nonzero {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H5RawFrame S.r) (j:Fin 2):
    h5ShiftedNormal D j≠0 := by
  intro hz
  have hh:shortToLong j D.x.val=0:=longPhysicalLin_injective _ (rationalRowGauge_det_ne_zero S.A)
    (hz.trans (map_zero _).symm)
  exact D.hx (Subtype.ext (shortToLong_injective j (hh.trans (map_zero _).symm)))

theorem h5_zero_short_response_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (S:RationalZeroStationData T) (D:H5RawFrame S.r)
    (probe:Fin 2→Fin 3→SourceField K) (hp:LinearIndependent (SourceField K) probe)
    (hAnn:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hzero:∀i:I,∀ j:Fin 2,probeLin probe
      (((symbolicTape T).V i*h5ShiftedNormal D j*(symbolicTape T).U i).mulVec (symbolicSource K))=0):False := by
  let F:=SourceField K
  let eta:=symbolicSource K
  let T':=symbolicTape T
  let u:=shortRow S.r 0 D.x
  let v:=shortRow S.r 1 D.x
  obtain ⟨i,hi0⟩:=no_quadric_no_smooth_gauge T' eta (symbolic_no_quadric hm hi hAtoms) S.A
  let a:=S.A.symm ((T'.U i).mulVec eta)
  have he(j:Fin 2):probeLin probe
      ((T'.V i).mulVec ((h5ShiftedNormal D j).mulVec ((T'.U i).mulVec eta)))=0:=by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    exact hzero i j
  have hs(j:Fin 2): (h5ShiftedNormal D j).mulVec ((T'.U i).mulVec eta)=
      a (Fin.castLE (by decide:2≤3) j) • u+a ⟨j.val+1,by omega⟩ • v:=by
    rw [h5ShiftedNormal,shifted_short_eval_general,rationalRowGauge_mulVec_symm]
    rfl
  have h0:a 0 • probeLin probe ((T'.V i).mulVec u)+a 1 • probeLin probe ((T'.V i).mulVec v)=0:=by
    have hh:=he 0
    rw [hs] at hh
    simpa [Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul] using hh
  have h1:a 1 • probeLin probe ((T'.V i).mulVec u)+a 2 • probeLin probe ((T'.V i).mulVec v)=0:=by
    have hh:=he 1
    rw [hs] at hh
    simpa [Matrix.mulVec_add,Matrix.mulVec_smul,map_add,map_smul] using hh
  obtain ⟨hu,hv⟩:=two_eval_to_two_vectors (a 0) (a 1) (a 2) hi0
    (probeLin probe ((T'.V i).mulVec u)) (probeLin probe ((T'.V i).mulVec v)) h0 h1
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hV:T.V i≠0:=(fun he=>hmin.no_zero_product i (by intro p q q' s s' p';simp [he]))
  obtain ⟨r,hr,hru,hrv⟩:=independent_vectors_projected_V_kernel_forces_literal_row (T.V i) hV probe hp hAnn u v D.hRows hu hv
  obtain ⟨H,hH,hProj⟩:=fixed_row_projection_matrix r hr
  apply generic_projected_kills_fixed_plane_terminal T hm.1 H hH (h5ShiftedNormal D 0)
    (h5_shift_nonzero D 0) probe hp hAnn _ (fun i=>hzero i 0)
  intro k
  let z:Fin 3→F:=(h5ShiftedNormal D 0).mulVec ((T'.U k).mulVec eta)
  refine ⟨z, (hProj z ?_).symm⟩
  rw [show z=(h5ShiftedNormal D 0).mulVec ((T'.U k).mulVec eta) from rfl,
    h5ShiftedNormal,shifted_short_eval_general,rationalRowGauge_mulVec_symm]
  change dotProduct (sourceConstVec r) (_ • u+_ • v)=0
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,hru,hrv,smul_zero,smul_zero,add_zero]

set_option pp.fullNames true
#print axioms shifted_short_eval_general
#print axioms rationalRowGauge_mulVec_symm
#print axioms h5_shift_nonzero
#print axioms h5_zero_short_response_impossible
end M3Integration
