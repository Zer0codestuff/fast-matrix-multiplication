import SymbolicConicGaugeHelpers
import ZeroStationSevenGroupExclusion
import SymbolicInactiveBank

/-! At least one high literal must be present in the rational
zero-station chart; five distinct active low directions would force
every literal active U to be low. Hence at most four low directions,
and the exact seven-moment obstruction requires at least eight nodes. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3NoConic MvPolynomial
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

theorem five_symbolic_low_nodes_fixed_quadric
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (P:FixedGenericProfile T)
    (hm:AtomMaximal T) (hi:Fintype.card I=21)
    (hd:P.d=3) (S:RationalZeroStationData T)
    (sigma:I→SourceField K) (hsigma:∀ i,S.w i≠0→sigma i≠0)
    (hA:∀ i,S.w i≠0→((symbolicTape T).U i).mulVec (symbolicSource K)=
        sigma i • S.A (affineQuad (S.t (S.g i))))
    (j:Fin 5→Fin S.n) (hj:Function.Injective j)
    (i:Fin 5→I) (hi':∀ k,S.g (i k)=j k∧S.w (i k)≠0∧literalLowU T (i k)) : ∃ c:Fin 6→K,∃ mu:SourceField K,c≠0∧mu≠0∧∀ x,quad (fun k=>sourceEmbedding K (c k)) (S.A x)=mu*conicEquation x := by
  have hmin:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) hi.le
  have hU(l:I):T.U l≠0:=minimal_U_nonzero hmin l
  have hpoint(k:Fin 5):∃ p:Fin 3→K,p≠0∧T.U (i k)∈pointBank p:=(hi' k).2.2
  choose p hp hP using hpoint
  have hline(k:Fin 5):∃ r:SourceField K,r≠0∧
      ((symbolicTape T).U (i k)).mulVec (symbolicSource K)=r • sourceConstVec (p k):=
    literal_low_ray_at_symbolic T (i k) (p k) (hp k) (hP k) (symbolic_eval_of_nonzero_literal _ (hU _))
  choose r hr hR using hline
  let tt:Fin 5→SourceField K:=S.t ∘ j
  let ss:Fin 5→SourceField K:=fun k=>sigma (i k)/r k
  have hs(k:Fin 5):ss k≠0:=div_ne_zero (hsigma _ (hi' k).2.1) (hr k)
  have hframe(k:Fin 5):sourceConstVec (p k)=ss k • S.A (affineQuad (tt k)):=by
    have hh:=(hR k).symm.trans (hA (i k) (hi' k).2.1)
    rw [(hi' k).1] at hh
    exact eq_div_smul_of_smul_eq (r k) (sigma (i k)) (hr k) _ _ hh
  exact fixed_quadric_of_five_rays (sourceEmbedding K) p S.A tt ss (S.ht.comp hj) hs hframe

set_option pp.fullNames true
#print axioms five_symbolic_low_nodes_fixed_quadric
end M3Integration
