import PhysicalBroadPartial
import CubePriorityNormalize
import WeakSmallRows
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
namespace PhysicalNumbering

theorem cube_minimal_numbering (N:PhysicalNumbering (K:=K) (I:=I) T ns333) (hI:Fintype.card I≤21):
    ∃N':PhysicalNumbering (K:=K) (I:=I) T ns333,
      rowMasksFromGraph ns333 N'.family.graph 0 2∈canonRows3 ∧
      ∀N'':PhysicalNumbering (K:=K) (I:=I) T ns333,
        rowMasksFromGraph ns333 N''.family.graph 0 2∈canonRows3→
        cubePriority (rowMasksFromGraph ns333 N'.family.graph 0 2)≤cubePriority (rowMasksFromGraph ns333 N''.family.graph 0 2):=by
  classical
  let P:Nat→Prop:=fun n=>∃M:PhysicalNumbering (K:=K) (I:=I) T ns333,
    rowMasksFromGraph ns333 M.family.graph 0 2∈canonRows3 ∧ cubePriority (rowMasksFromGraph ns333 M.family.graph 0 2)=n
  obtain ⟨g,hg,hA⟩:=cube_graph_rows_normalized N.family.graph (N.family.cubeReady_of_family hI)
  obtain ⟨N0,hN0⟩:=N.orbit_has_numbering g hg
  have hn:∃n,P n:=⟨cubePriority (rowMasksFromGraph ns333 N0.family.graph 0 2),N0,by rw [hN0];exact hA,rfl⟩
  obtain ⟨N',hA',hscore⟩:=Nat.find_spec hn
  refine ⟨N',hA',?_⟩
  intro N'' hA''
  rw [hscore]
  exact Nat.find_min' hn ⟨N'',hA'',rfl⟩

theorem cube_preferred_of_minimal (N:PhysicalNumbering (K:=K) (I:=I) T ns333)
    (hA:rowMasksFromGraph ns333 N.family.graph 0 2∈canonRows3)
    (hmin:∀N':PhysicalNumbering (K:=K) (I:=I) T ns333,rowMasksFromGraph ns333 N'.family.graph 0 2∈canonRows3→
      cubePriority (rowMasksFromGraph ns333 N.family.graph 0 2)≤cubePriority (rowMasksFromGraph ns333 N'.family.graph 0 2)):
    cubePreferred (rowMasksFromGraph ns333 N.family.graph 0 2) N.family.graph=true:=by
  let g:=N.family.graph
  let A:=rowMasksFromGraph ns333 g 0 2
  have hb:g.bounded ns333=true:=N.family.graph_bounded
  have hbound:g.ab<512 ∧ g.bc<512 ∧ g.ca<512:=of_decide_eq_true hb
  have hscore (k:Nat) (hk:k<3):cubePriority A≤cubePairScore (cubeMask g k):=by
    by_contra hn
    have hlt:cubePairScore (cubeMask g k)<cubePriority A:=by omega
    have hm:cubeMask g k<512:=by
      have hh:k=0∨k=1∨k=2:=by omega
      rcases hh with rfl|rfl|rfl
      · exact hbound.1
      · exact hbound.2.1
      · exact hbound.2.2
    obtain ⟨rev,p,hp,hCan,hP⟩:=cubePairScore_witness (cubeMask g k) hm (hlt.trans (cubePriority_lt A hA))
    let G:=g.relabel ns333 (cubePairAxes k rev) cubeIdPerms
    obtain ⟨N1,hN1⟩:=N.orbit_has_numbering G (cubePairAxes_orbit g k rev hk)
    obtain ⟨G',hg',hA',hB'⟩:=relabel_sorted_rows ns333 G p hp
    obtain ⟨N2,hN2⟩:=N1.orbit_has_numbering G' (by rw [hN1];exact hg')
    have he:rowMasksFromGraph ns333 N2.family.graph 0 2=permRows p (cubePairRows (cubeMask g k) rev):=by
      rw [hN2,hA',show rowMasksFromGraph ns333 G 0 2=cubePairRows (cubeMask g k) rev from cubePairRows_axes g k rev hk]
    have hq:=hmin N2 (he.symm ▸ hCan)
    change cubePriority A≤_ at hq
    rw [he,hP] at hq
    omega
  change cubePreferred A g=true
  unfold cubePreferred
  simp [show cubePriority A≤cubePairScore g.ab from hscore 0 (by decide),show cubePriority A≤cubePairScore g.bc from hscore 1 (by decide),show cubePriority A≤cubePairScore g.ca from hscore 2 (by decide)]

end PhysicalNumbering
end M3Graph
#print axioms M3Graph.PhysicalNumbering.cube_minimal_numbering
#print axioms M3Graph.PhysicalNumbering.cube_preferred_of_minimal
