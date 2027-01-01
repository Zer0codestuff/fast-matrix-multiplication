import PairBankRebase
import RestrictedGroupCost

/-! Disjoint common-V groups may each replace one literal U with
their exact weighted aggregate by a full Brent-preserving exchange.
Over an algebraic closure of the source field, no specialization of
the source or movement of the rational weights is required. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I J:Type*} [Field F] [Fintype I] [DecidableEq I] [DecidableEq J]

theorem commonV_disjoint_aggregate_rebase
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact)
    (S:Finset J) (G:J→Finset I) (rep:J→I)
    (hRep:∀j∈S,rep j∈G j)
    (hDisj:∀j∈S,∀k∈S,j≠k→Disjoint (G j) (G k))
    (c:J→I→F) (hc:∀j∈S,c j (rep j)≠0)
    (d:J→I→F) (hd:∀j∈S,∀i∈G j,T.V i=d j i • T.V (rep j)):
    ∃T':MatrixTape F (Fin 3) (Fin 3) (Fin 3) I,T'.BrentExact∧T'.V=T.V∧
      (∀j∈S,T'.U (rep j)=∑i∈G j,(c j i*d j i) • T.U i)∧
      (∀i, (∀j∈S,i≠rep j)→T'.U i=T.U i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨T,h,rfl,by simp,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨T0,h0,hV,hU,hOther⟩:=ih
      (fun k hk=>hRep k (Finset.mem_insert_of_mem hk))
      (fun k hk l hl hne=>hDisj k (Finset.mem_insert_of_mem hk) l (Finset.mem_insert_of_mem hl) hne)
      (fun k hk=>hc k (Finset.mem_insert_of_mem hk))
      (fun k hk i hi=>hd k (Finset.mem_insert_of_mem hk) i hi)
    have hJ:rep j∈G j:=hRep j (Finset.mem_insert_self _ _)
    have hNo(i:I)(hi:i∈G j)(k:J)(hk:k∈S):i≠rep k:=by
      intro he
      exact Finset.disjoint_left.mp (hDisj j (Finset.mem_insert_self _ _) k
        (Finset.mem_insert_of_mem hk) (fun hz=>hj (hz.symm ▸ hk))) hi (he.symm ▸ hRep k (Finset.mem_insert_of_mem hk))
    let l:I→F:=fun i=>if i∈G j then c j i else 0
    let X:=∑i∈G j,(c j i*d j i) • T.U i
    let Y:=T.V (rep j)
    have hl:l (rep j)≠0:=by simpa [l,hJ] using hc j (Finset.mem_insert_self _ _)
    have hPair(p q q' s:Fin 3):
        ∑i,l i*(T0.U i p q*T0.V i q' s)=X p q*Y q' s:=by
      rw [←Finset.sum_subset (Finset.subset_univ (G j)) (fun i _ hi=>by simp [l,hi])]
      simp only [X,Matrix.sum_apply,Finset.sum_mul,Matrix.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hOther i (hNo i hi),hV,hd j (Finset.mem_insert_self _ _) i hi]
      simp only [l,if_pos hi,Matrix.smul_apply,smul_eq_mul,Y]
      ring
    let T':=T0.exchange (rep j) l X Y
    have hExact:=h0.exchange (rep j) l X Y hl hPair
    have hEqV:T'.V=T.V:=by
      funext i
      by_cases hi:i=rep j
      · simp [T',MatrixTape.exchange,hi,Y]
      · simp [T',MatrixTape.exchange,hi,hV]
    refine ⟨T',hExact,hEqV,?_,?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · simp [T',MatrixTape.exchange,X]
      · have he:rep k≠rep j:=(hNo (rep j) hJ k hk).symm
        simpa [T',MatrixTape.exchange,he] using hU k hk
    · intro i hi
      have hne:i≠rep j:=hi j (Finset.mem_insert_self _ _)
      simpa [T',MatrixTape.exchange,hne] using hOther i (fun k hk=>hi k (Finset.mem_insert_of_mem hk))

set_option pp.fullNames true
#print axioms commonV_disjoint_aggregate_rebase
end M3Integration
