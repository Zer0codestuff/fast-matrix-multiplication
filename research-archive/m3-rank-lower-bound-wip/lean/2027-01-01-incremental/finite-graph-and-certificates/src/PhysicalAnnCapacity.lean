import PhysicalAnnLane
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem ann_pair_cap (fr:AnnPhysicalFrame (K:=K) F k d) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (i j:Fin (s.size d)) (hn:i≠j):
    (actualAnnPairLabels (F.literal hs) k d i j).card≤3:=by
  apply fr.pair_wrow_cap hI i j hn
  · intro x hx
    exact fr.ann_zero hs x i (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
  · intro x hx
    exact fr.ann_zero hs x j (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2

/-- Three distinct inferred d-axis annihilators force a zero literal W
factor, impossible in an exact minimal tape. -/
theorem no_three_ann (fr:AnnPhysicalFrame (K:=K) F k d) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (x:I)
    (e:Fin 3→Fin (s.size d)) (he:Function.Injective e)
    (ha:∀u,annTest s F.graph (F.label x) k d (e u)=true):False:=by
  let H:=laneAnnihilator (Submodule.span K (Set.range (fun u=>fr.drow (e u))))
  have hdim:Module.finrank K H=0:=by
    have hh:=annihilator_dimension (fun u=>fr.drow (e u)) (fr.d_triple_independent hI e he)
    change Module.finrank K H + 3 = 3 at hh
    omega
  have hH:H=⊥:=Submodule.finrank_eq_zero.mp hdim
  have hW:=fr.w_column_annihilator (fun u=>fr.drow (e u)) x (fun u=>fr.ann_zero hs x (e u) (ha u))
  change fr.T.W x∈columnBank H at hW
  rw [hH] at hW
  apply minimal_U_nonzero (minimal_rotate (minimal_rotate fr.minimal)) x
  ext u v
  have hh:(fun u=>fr.T.W x u v)=0:=by simpa using hW v
  exact congrFun hh u

/-- No label outside a k station can annihilate both d axes missed by
that station, since adjoining it would create a fourth point-bank label. -/
theorem no_ann_outside_station (fr:AnnPhysicalFrame (K:=K) F k d) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (x:I)
    (i:Fin (s.size k)) (j j':Fin (s.size d)) (hn:j≠j') (hx:x∉F.supports k i)
    (h1:annTest s F.graph (F.label x) k d j=true) (h2:annTest s F.graph (F.label x) k d j'=true)
    (hm1:keyEdges s F.graph k i d j=false) (hm2:keyEdges s F.graph k i d j'=false):False:=by
  have hd1:Disjoint (F.supports k i) (F.supports d j):=(fr.edgeMiss k d i j fr.hk fr.hd fr.hkd i.isLt j.isLt).mp hm1
  have hd2:Disjoint (F.supports k i) (F.supports d j'):=(fr.edgeMiss k d i j' fr.hk fr.hd fr.hkd i.isLt j'.isLt).mp hm2
  rw [←(fr.d_facts j).2.2] at hd1
  rw [←(fr.d_facts j').2.2] at hd2
  have hcap:=fr.pair_wrow_cap hI j j' hn (insert x (F.supports k i))
    (fun y hy=>by rcases Finset.mem_insert.mp hy with rfl|hy
                  · exact fr.ann_zero hs y j h1
                  · exact missed_atom_W_plane fr.minimal.1 (by simp) _ _ (fr.d_facts j).1 (fr.atomK i i.isLt) hd1 y hy)
    (fun y hy=>by rcases Finset.mem_insert.mp hy with rfl|hy
                  · exact fr.ann_zero hs y j' h2
                  · exact missed_atom_W_plane fr.minimal.1 (by simp) _ _ (fr.d_facts j').1 (fr.atomK i i.isLt) hd2 y hy)
  rw [Finset.card_insert_of_notMem hx,(fr.atomK i i.isLt).1] at hcap
  omega

end AnnPhysicalFrame
end M3Graph
