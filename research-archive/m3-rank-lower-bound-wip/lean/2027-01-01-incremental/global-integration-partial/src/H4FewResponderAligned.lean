import H4ResponderGroups
import H4NativeProjectedMoments

/-! Native projected moments are aligned when at most two node
classes respond. All nonresponders have actual fixed literal row
references. There is a nonzero nine-moment two-vector codeword;
for at most nine nodes the earlier native contradiction closes. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def gaugeMatrixEquiv {F:Type*} [Field F] (M:MatThree F) (hM:M.det≠0):
    (Fin 3→F)≃ₗ[F](Fin 3→F):=
  LinearEquiv.ofBijective M.mulVecLin ⟨Matrix.mulVec_injective_of_det_ne_zero hM,
    LinearMap.surjective_of_injective (Matrix.mulVec_injective_of_det_ne_zero hM)⟩

def h4RightEquiv {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {S:RationalZeroStationData T} (D:H4MatchedGauge T S):
    (Fin 3→SourceField K)≃ₗ[SourceField K](Fin 3→SourceField K):=
  gaugeMatrixEquiv (chainRightGauge D.c0 D.c1 D.c2).transpose (by rw [Matrix.det_transpose];exact D.hGauge)

theorem symbolic_h4_passive_group_aligned
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (f:Fin 3→SourceField K) (j:Fin S.S.n) (hj:j∉symbolicH4Responders S.S D probe):
    symGroupExterior (S.S.t j) (alignedGroupRow (symbolicTape T) f (h4RightEquiv D) S.S.g S.S.w S.sigma j)=0 := by
  let F:=SourceField K
  let A:=affineQuad (S.S.t j)
  have hmem:alignedGroupRow (symbolicTape T) f (h4RightEquiv D) S.S.g S.S.w S.sigma j∈F∙A:=by
    unfold alignedGroupRow
    apply Submodule.sum_mem
    intro i hi'
    have hgi:S.S.g i=j:=(Finset.mem_filter.mp hi').2
    by_cases hw:S.S.w i=0
    · simp [hw]
    · obtain ⟨a,b,tau,ha,hb,htau,hV,hB⟩:=symbolic_h4_passive_reference hm hi S D probe hp he i hw (hgi.symm ▸ hj)
      have hV':(symbolicTape T).V i=Matrix.vecMulVec (sourceConstVec a) (sourceConstVec b):=by
        change (T.V i).map (sourceEmbedding K)=_
        rw [hV];ext p q;simp [sourceConstVec,Matrix.vecMulVec_apply,map_mul]
      have hB':(h4RightEquiv D) (sourceConstVec b)=tau • A:=by
        change (chainRightGauge D.c0 D.c1 D.c2).transpose.mulVec (sourceConstVec b)=tau • A
        simpa [A,hgi] using hB
      have hTr:(Matrix.vecMulVec (sourceConstVec a) (sourceConstVec b)).transpose=
          Matrix.vecMulVec (sourceConstVec b) (sourceConstVec a):=by
        ext p q
        simp [Matrix.vecMulVec_apply,mul_comm]
      rw [hV',hTr,Matrix.vecMulVec_mulVec,op_smul_eq_smul,map_smul,hB']
      exact (F∙A).smul_mem _ ((F∙A).smul_mem _ ((F∙A).smul_mem _ (Submodule.mem_span_singleton_self A)))
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hmem
  rw [←hc]
  funext ij
  rcases ij with ⟨p,q⟩
  simp [symGroupExterior,A,Pi.smul_apply,smul_eq_mul]
  ring

set_option pp.fullNames true
#print axioms symbolic_h4_passive_group_aligned
end M3Integration
