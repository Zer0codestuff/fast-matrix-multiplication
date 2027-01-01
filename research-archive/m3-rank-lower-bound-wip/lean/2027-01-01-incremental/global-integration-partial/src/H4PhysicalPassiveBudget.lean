import H4FewResponderMoments
import H4PassiveHighLabels
import H4PassiveCount

/-! Choose one fixed literal V row reference for every passive
node. The primitive relative gauge has degree at most one; all
high passive literal labels lie in a three-dimensional U bank.
This includes all labels in every high passive group. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms MvPolynomial
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

def symbolicH4Active {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (S:RationalZeroStationData T):Finset I:=Finset.univ.filter fun i=>S.w i≠0

theorem symbolic_h4_high_passive_bound
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I=21)
    {P:FixedGenericProfile T} {hd:P.d=3} (S:RationalMovingZeroStation T P hd)
    (D:H4MatchedGauge T S.S) (probe:Fin 2→Fin 3→SourceField K)
    (hp:LinearIndependent (SourceField K) probe) (he:∀j,dotProduct (probe j) (symbolicSource K)=0)
    (hResp:(symbolicH4Responders S.S D probe).card≤2) (hn:10≤S.S.n):
    (highPassiveLabels S.S.g (symbolicH4Active S.S) S.low (symbolicH4Responders S.S D probe)).card≤5 := by
  let F:=SourceField K
  let R:=symbolicH4Responders S.S D probe
  let P0:=Finset.univ\R
  let J:Type _:=↥P0
  let G:=highPassiveLabels S.S.g (symbolicH4Active S.S) S.low R
  have hP:P0.card+R.card=S.S.n:=by
    change (Finset.univ\R).card+R.card=S.S.n
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  have hR:R.card≤2:=hResp
  have hJ:7≤Fintype.card J:=by rw [Fintype.card_coe];omega
  have hJ0:Nonempty J:=Fintype.card_pos_iff.mp (by omega:Fintype.card J>0)
  let j0:J:=Classical.choice hJ0
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hact(j:J):∃i:I,S.S.g i=j.val∧S.S.w i≠0:=S.S.hact j.val
  choose rep hrep using hact
  have hRef(j:J):∃a b:Fin 3→K,∃tau:F,a≠0∧b≠0∧tau≠0∧T.V (rep j)=Matrix.vecMulVec a b∧
      (chainRightGauge D.c0 D.c1 D.c2).transpose.mulVec (sourceConstVec b)=tau • affineQuad (S.S.t j.val):=by
    have hpas:j.val∉R:=(Finset.mem_sdiff.mp j.property).2
    obtain ⟨a,b,tau,ha,hb,ht,hV,hB⟩:=symbolic_h4_passive_reference hm hi S D probe hp he (rep j) (hrep j).2
      (by rw [(hrep j).1];exact hpas)
    exact ⟨a,b,tau,ha,hb,ht,hV,by simpa [(hrep j).1] using hB⟩
  choose a b tau href using hRef
  let L:=rationalRowGauge S.S.A
  let A:=L⁻¹
  let H:MatThree F:=(chainRightGauge D.c0 D.c1 D.c2).transpose
  have hL:L.det≠0:=rationalRowGauge_det_ne_zero S.S.A
  have hA:A.det≠0:=by
    intro hz
    have hh:=congrArg Matrix.det (Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL))
    rw [Matrix.det_mul,Matrix.det_one,show (L⁻¹).det=0 from hz,mul_zero] at hh
    exact zero_ne_one hh
  have hH:H.det≠0:=by rw [show H=(chainRightGauge D.c0 D.c1 D.c2).transpose from rfl,Matrix.det_transpose];exact D.hGauge
  have hAe(x:Fin 3→F):A.mulVec x=S.S.A x:=by
    apply S.S.A.symm.injective
    rw [←rationalRowGauge_eval,S.S.A.symm_apply_apply]
    change L.mulVec (L⁻¹.mulVec x)=x
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),Matrix.one_mulVec]
  let g:I→J:=fun i=>if h:S.S.g i∈P0 then ⟨S.S.g i,h⟩ else j0
  have hG(i:I)(hi:i∈G):S.S.w i≠0∧S.S.g i∉S.low∧S.S.g i∉R:=by
    have hh:=Finset.mem_filter.mp hi
    have hw: S.S.w i≠0:=(Finset.mem_filter.mp hh.1).2
    have hL:=Finset.mem_sdiff.mp hh.2
    exact ⟨hw,fun h=>hL.2 (Finset.mem_union_left _ h),fun h=>hL.2 (Finset.mem_union_right _ h)⟩
  have hg(i:I)(hi:i∈G):(g i).val=S.S.g i:=by
    have hP:S.S.g i∈P0:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hG i hi).2.2⟩
    simp [g,hP]
  apply symbolic_passive_high_labels_le_five T hm.1 hi.le b (fun j=>(href j).2.1) (fun j=>S.S.t j.val)
    (S.S.ht.comp Subtype.val_injective) A H hA hH tau (fun j=>(href j).2.2.1) (fun j=>(href j).2.2.2.2)
    hJ rep (fun j=>minimal_U_nonzero hmin (rep j)) (fun j=>S.sigma (rep j)) (fun j=>S.hsigma _ (hrep j).2) _ G g S.sigma
    (fun i hi=>S.hsigma _ (hG i hi).1) _ _
  · intro j
    rw [hAe,←(hrep j).1]
    exact S.hEval _ (hrep j).2
  · intro i hi
    rw [hAe,hg i hi]
    exact S.hEval i (hG i hi).1
  · intro i hi a' b' houter
    have ha':a'≠0:=by intro hz;apply minimal_U_nonzero hmin i;rw [houter,hz,Matrix.zero_vecMulVec]
    have hLow:literalLowU T i:=by
      refine ⟨a',ha',?_⟩
      intro q
      rw [houter]
      exact Submodule.mem_span_singleton.mpr ⟨b' q,by funext p;simp [Pi.smul_apply,smul_eq_mul,Matrix.col,Matrix.vecMulVec_apply,mul_comm]⟩
    exact (hG i hi).2.1 ((S.lowSpec _).mpr ⟨i,rfl,(hG i hi).1,hLow⟩)

set_option pp.fullNames true
#print axioms symbolic_h4_high_passive_bound
end M3Integration
