import SymbolicCommonRowData
import CommonRowNondominantTerminal

/-! Fixed generic t1/e5 profiles are impossible. The common-row
response and native first bank are obtained from the dense symbolic
kernel basis. The zero-coordinate split uses the same derivative
source; no algebraic-closure differentiation or separability. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicSourceDerivations
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) :
    SourceDerivations (symbolicTape T) (symbolicSource K) where
  D:=directionalD K
  rule:=directionalD_productRule K
  coordinate:=fun v=>by
    funext j
    exact directionalD_coord K v j
  constantU:=fun v i=>by
    ext p q
    exact directionalD_constant K v (T.U i p q)
  constantV:=fun v i=>by
    ext p q
    exact directionalD_constant K v (T.V i p q)

theorem symbolic_fixed_vector_derivative_zero (v:Fin 3→SourceField K) (x:Fin 3→K) :
    derivativeVec (directionalD K v) (sourceConstVec x)=0 := by
  funext j
  exact directionalD_constant K v (x j)

set_option maxHeartbeats 800000 in
theorem symbolic_t1_e5_profile_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21) (hAtoms:(cAtoms T).card≤1)
    (ht:P.t=1) (he:P.e=5) : False := by
  let k:Fin P.t:=⟨0,by omega⟩
  let T':=symbolicTape T
  let eta:=symbolicSource K
  let E:=symbolicFirstBank P
  have heta:=symbolicSource_ne_zero K
  have h':T'.BrentExact:=symbolicTape_exact hm.1
  obtain ⟨f,L,z,hf,hL,hfe,hB⟩:=symbolic_commonRow_rep_data P hm hi hAtoms ht (by omega) k
  let Pinv:=L.transpose⁻¹
  have hLt:L.transpose.det≠0:=by rwa [Matrix.det_transpose]
  have hP:Pinv*L.transpose=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hLt)
  have hP':L.transpose*Pinv=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hLt)
  have hE:E≤T'.physicalE eta:=symbolicFirstBank_le_physicalE P
  have hEd:Module.finrank (SourceField K) E=5:=(symbolicFirstBank_dimension P hm hi hAtoms).trans he
  have hSym:∀ C∈E,(C*L).transpose=C*L:=
    symbolic_firstBank_common_row_symmetry P hm.1 f L z hf hB
  let D:=symbolicSourceDerivations T
  by_cases hn:∀ i,z i≠0
  · exact commonrow_all_active_tangent T' h' hi eta heta D f hf hfe L Pinv hP hP' z hn hB
      E hE (by omega) hSym (symbolic_no_quadric hm hi hAtoms)
  · push Not at hn
    obtain ⟨j,hj⟩:=hn
    let Z:Finset I:=Finset.univ.filter (fun i=>z i=0)
    have hZ:Z.Nonempty:=⟨j,by simp [Z,hj]⟩
    have hz:∀ i,i∈Z↔z i=0:=by intro i;simp [Z]
    have hzero:∀ i∈Z,(T'.V i).transpose.mulVec f=0 := by
      intro i hiZ
      have hh:=commonRow_native_table T' eta f L z hB i
      rw [(hz i).mp hiZ,zero_smul] at hh
      have he:=congrArg (Pinv.mulVec) hh
      rw [Matrix.mulVec_mulVec,hP,Matrix.one_mulVec,Matrix.mulVec_zero] at he
      exact he
    have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
    have hv:∀ i,T.V i≠0:=minimal_U_nonzero (exact_length21_minimal hm.1.rotate (by decide) (by decide) (by decide) hi.le)
    obtain ⟨kappa,d,hk,hfk,hcol⟩:=symbolic_inactive_fixed_column T hv f hf hfe Z hZ hzero
    let k0:=sourceConstVec kappa
    let d0:↥Z→Fin 3→SourceField K:=fun i=>sourceConstVec (d i)
    have hV:∀ i:↥Z,T'.V i.val=Matrix.vecMulVec k0 (d0 i):=by
      intro i
      change (T.V i.val).map (sourceEmbedding K)=_
      rw [hcol i]
      ext p q
      simp [Matrix.vecMulVec_apply,sourceConstVec,k0,d0,map_mul]
    exact commonrow_inactive_tangent T' h' hi eta heta D f hf hfe L Pinv hP hP' z hB Z hz
      k0 (symbolic_constant_not_source_span kappa hk) hfk d0 hV
      (fun theta=>symbolic_fixed_vector_derivative_zero theta kappa)
      (fun theta i=>symbolic_fixed_vector_derivative_zero theta (d i)) E hE hEd hSym

set_option pp.fullNames true
#print axioms symbolicSourceDerivations
#print axioms symbolic_fixed_vector_derivative_zero
#print axioms symbolic_t1_e5_profile_impossible
end M3Integration
