import H4FewResponderAligned
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicH4MomentCode {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K):Fin S.S.n→Fin 2→SourceField K:=
  fun j p=>alignedGroupRow (symbolicTape T) (probe p) (h4RightEquiv D) S.S.g S.S.w S.sigma j 0

theorem symbolic_h4_moment_code_nonzero
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hResp:(symbolicH4Responders S.S D probe).card≤2):
    let v:=symbolicH4MomentCode S D probe
    v≠0∧∀k:Fin 9,∑j:Fin S.S.n,(S.S.t j)^k.val • v j=0 := by
  let v:=symbolicH4MomentCode S D probe
  let B:=h4RightEquiv D
  have hMom(p:Fin 2):=projected_native_quartic_group_identity (symbolicTape T) (symbolicTape_exact hm.1)
    (symbolicSource K) (probe p) (he p) S.S.A B S.S.g S.S.w S.sigma S.S.t S.hEval S.S.C S.S.hC
  have hAlign(p:Fin 2):∀j,alignedGroupRow (symbolicTape T) (probe p) B S.S.g S.S.w S.sigma j=v j p • affineQuad (S.S.t j):=
    projected_group_aligned_of_two_responders S.S.t S.S.ht _ _ hResp
      (fun j hj=>symbolic_h4_passive_group_aligned hm hi S D probe hp he (probe p) j hj) (hMom p)
  have hMom9(p:Fin 2):∀k:Fin 9,∑j:Fin S.S.n,(S.S.t j)^k.val*v j p=0:=by
    have hh:=aligned_group_nine_moments S.S.t (fun j=>v j p) (by
      intro k
      simp_rw [←hAlign p]
      exact hMom p k)
    intro k
    simpa only [mul_comm] using hh k
  refine ⟨?_,?_⟩
  · intro hz
    let f:=probe 0
    have hf:f≠0:=hp.ne_zero 0
    obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hf
    let theta:Fin 3→SourceField K:=Pi.single j 1
    have hθ:dotProduct f theta≠0:=by simpa [theta,dotProduct_single] using hj
    apply field_high_groups_cannot_all_vanish (symbolicTape T) (symbolicTape_exact hm.1) f theta hθ S.S.g S.S.w S.sigma S.S.t S.S.C S.S.hC S.S.hCI S.low S.hlow S.highSpec
    intro j p
    have hη:alignedGroupRow (symbolicTape T) f B S.S.g S.S.w S.sigma j=0:=by
      rw [hAlign 0,show v j 0=0 from congrFun (congrFun hz j) 0,zero_smul]
    have hsum:∑i∈Finset.univ.filter (fun i=>S.S.g i=j),(S.S.w i*S.sigma i) • ((symbolicTape T).V i).transpose.mulVec f=0:=by
      apply B.injective
      rw [map_sum,map_zero]
      simp only [map_smul]
      exact hη
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hsum p
  · intro k
    funext p
    simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hMom9 p k

set_option pp.fullNames true
#print axioms symbolic_h4_moment_code_nonzero
end M3Integration
