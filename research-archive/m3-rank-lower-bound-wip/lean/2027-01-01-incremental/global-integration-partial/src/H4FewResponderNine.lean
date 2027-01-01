import H4FewResponderAligned
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_h4_at_most_nine_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hResp:(symbolicH4Responders S.S D probe).card≤2) (hn:S.S.n≤9):False := by
  let f:=probe 0
  have hf:f≠0:=hp.ne_zero 0
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hf
  let theta:Fin 3→SourceField K:=Pi.single j 1
  have hθ:dotProduct f theta≠0:=by simpa [theta,dotProduct_single] using hj
  exact h4_nine_or_fewer_projected_groups_impossible (symbolicTape T) (symbolicTape_exact hm.1) (symbolicSource K) f theta (he 0) hθ
    S.S.A (h4RightEquiv D) S.S.g S.S.w S.sigma S.S.t S.S.ht hn S.hEval S.S.C S.S.hC S.S.hCI
    S.low (symbolicH4Responders S.S D probe) S.hlow hResp S.highSpec
    (fun j hj=>symbolic_h4_passive_group_aligned hm hi S D probe hp he f j hj)

set_option pp.fullNames true
#print axioms symbolic_h4_at_most_nine_impossible
end M3Integration
