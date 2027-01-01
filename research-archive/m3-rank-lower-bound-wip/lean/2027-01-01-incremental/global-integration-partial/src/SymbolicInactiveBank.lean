import SymbolicFixedLine
import AtomGeometry

/-! Native common-row response with a zero second-word coordinate
forces the entire inactive literal V bank into one fixed original
column pointbank. No geometric dominance classification. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Conductor M3Atoms
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]

theorem symbolic_eval_of_nonzero_literal (A:MatThree K) (hA:A≠0) :
    (A.map (sourceEmbedding K)).mulVec (symbolicSource K)≠0 := by
  intro hz
  have hex:∃ p:Fin 3,(fun q=>A p q)≠0:=by
    by_contra! h
    apply hA
    ext p q
    exact congrFun (h p) q
  obtain ⟨p,hp⟩:=hex
  have hh:=congrFun hz p
  change dotProduct (sourceConstVec (fun q=>A p q)) (symbolicSource K)=0 at hh
  exact symbolicSource_dot_fixed_nonzero _ hp hh

theorem symbolic_inactive_fixed_column
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (hV:∀ i,T.V i≠0) (f:Fin 3→SourceField K) (hf:f≠0)
    (hfe:dotProduct f (symbolicSource K)=0)
    (Z:Finset I) (hZ:Z.Nonempty)
    (hzero:∀ i∈Z,((symbolicTape T).V i).transpose.mulVec f=0) :
    ∃ (kappa:Fin 3→K) (d:↥Z→Fin 3→K),kappa≠0 ∧
      dotProduct f (sourceConstVec kappa)=0∧
      ∀ i:↥Z,T.V i.val=Matrix.vecMulVec kappa (d i) := by
  obtain ⟨i,hi⟩:=hZ
  have hex:∃ s:Fin 3,(fun q=>T.V i q s)≠0:=by
    by_contra! h
    apply hV i
    ext p q
    exact congrFun (h q) p
  obtain ⟨s,hs⟩:=hex
  let kappa:Fin 3→K:=fun q=>T.V i q s
  have hfk:dotProduct f (sourceConstVec kappa)=0:=by
    have hh:=congrFun (hzero i hi) s
    change dotProduct (sourceConstVec kappa) f=0 at hh
    rwa [dotProduct_comm] at hh
  have hcol(j:↥Z)(t:Fin 3):(fun q=>T.V j.val q t)∈K∙kappa:=by
    apply fixed_annihilator_ray kappa hs f hf hfe hfk
    have hh:=congrFun (hzero j.val j.property) t
    change dotProduct (sourceConstVec (fun q=>T.V j.val q t)) f=0 at hh
    rwa [dotProduct_comm] at hh
  have hd(j:↥Z)(t:Fin 3):∃ c:K,(fun q=>T.V j.val q t)=c • kappa:=by
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hcol j t)
    exact ⟨c,hc.symm⟩
  choose d hd using hd
  refine ⟨kappa,d,hs,hfk,?_⟩
  intro j
  ext p q
  have hh:=congrFun (hd j q) p
  change T.V j.val p q=d j q*kappa p at hh
  rw [Matrix.vecMulVec_apply,mul_comm]
  exact hh

set_option pp.fullNames true
#print axioms symbolic_eval_of_nonzero_literal
#print axioms symbolic_inactive_fixed_column
end M3Integration
