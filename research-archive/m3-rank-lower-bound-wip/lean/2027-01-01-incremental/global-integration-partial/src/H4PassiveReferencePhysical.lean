import H4ResponderDefs
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem symbolic_h4_passive_reference
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (i:I) (hw:S.S.w i≠0) (hPassive:S.S.g i∉symbolicH4Responders S.S D probe):
    ∃a b:Fin 3→K,∃tau:SourceField K,a≠0∧b≠0∧tau≠0∧T.V i=Matrix.vecMulVec a b∧
      (chainRightGauge D.c0 D.c1 D.c2).transpose.mulVec (sourceConstVec b)=tau • affineQuad (S.S.t (S.S.g i)) := by
  let F:=SourceField K
  let M:=projectedVBank probe ((symbolicTape T).V i)
  let t:=S.S.t (S.S.g i)
  let s:=S.sigma i
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hP:(symbolicH4Pair S.S D probe i).1=0:=by
    by_contra hn
    exact hPassive (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,rfl,hw,hn⟩)
  have hb:=chainResponsePair_blocks (symbolicTape T) (symbolicSource K) probe S.S.r (rationalRowGauge S.S.A) D.c0 D.c1 D.c2 i
  have hA:(rationalRowGauge S.S.A).mulVec (((symbolicTape T).U i).mulVec (symbolicSource K))=s • affineQuad t:=by
    rw [rationalRowGauge_eval,S.hEval i hw,map_smul,S.S.A.symm_apply_apply]
  rw [hA] at hb
  have hEq:Prod.fst (symbolicH4Pair S.S D probe i)=0:=hP
  have hCell(j:Fin 2): M.mulVec (![D.c0,D.c1,D.c2] (Fin.castLE (by decide:2≤3) j))+
      t • M.mulVec (![D.c0,D.c1,D.c2] ⟨j.val+1,by omega⟩)=0:=by
    funext p
    have hh:=congrFun (congrFun (congrArg Prod.fst hb) p) j
    change (symbolicH4Pair S.S D probe i).1 p j=_ at hh
    rw [hP] at hh
    have hs:s≠0:=S.hsigma i hw
    apply mul_left_cancel₀ hs
    simp only [Matrix.zero_apply,affineQuad,Pi.smul_apply,smul_eq_mul,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one] at hh ⊢
    have hM(q:Fin 3):probeLin probe (((symbolicTape T).V i).mulVec (![D.c0,D.c1,D.c2] q))=
        M.mulVec (![D.c0,D.c1,D.c2] q):=by
      change (Matrix.of probe).mulVec (((symbolicTape T).V i).mulVec _)=((Matrix.of probe)*(symbolicTape T).V i).mulVec _
      rw [Matrix.mulVec_mulVec]
    simp_rw [hM] at hh
    change s*(M.mulVec _ p+t*M.mulVec _ p)=s*0
    change 0=s*(M.mulVec _ p)+(s*t)*(M.mulVec _ p) at hh
    linear_combination -hh
  exact passive_literal_reference (T.V i) ((fun he=>hmin.no_zero_product i (by intro p q q' s s' p';simp [he]))) probe hp he D.c0 D.c1 D.c2 t D.hGauge (hCell 0) (hCell 1)

set_option pp.fullNames true
#print axioms symbolic_h4_passive_reference
end M3Integration
