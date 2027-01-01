import PhysicalAnnIndependence
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

/-- Independent inferred row covectors give exact orthogonal-lane dimension. -/
theorem annihilator_dimension {n:Nat} (r:Fin n→Fin 3→K) (hr:LinearIndependent K r):
    Module.finrank K (laneAnnihilator (Submodule.span K (Set.range r))) + n=3:=by
  have hh:=laneAnnihilator_finrank (Submodule.span K (Set.range r))
  simp only [finrank_span_eq_card hr,Fintype.card_fin] at hh
  exact hh

theorem w_column_annihilator {n:Nat} (r:Fin n→Fin 3→K) (x:I)
    (hz:∀j,wRow fr.T (r j) x=0):fr.T.W x∈columnBank (laneAnnihilator (Submodule.span K (Set.range r))):=by
  intro p
  change (fun u=>fr.T.W x u p)∈laneAnnihilator (Submodule.span K (Set.range r))
  apply (Submodule.mem_dualAnnihilator (dotLin (fun u=>fr.T.W x u p))).mpr
  intro v hv
  have hspan:Submodule.span K (Set.range r)≤(dotLin (fun u=>fr.T.W x u p)).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (by simpa [dotLin,dotProduct_comm,wRow,Matrix.vecMul] using congrFun (hz j) p)
  exact LinearMap.mem_ker.mp (hspan hv)

/-- Every inferred d-axis plane contains at most eight literal factors. -/
theorem ann_plane_cap (fr:AnnPhysicalFrame (K:=K) F k d) (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d)):
    (actualAnnLabels (F.literal hs) k d j).card≤8:=by
  have hrow:fr.drow j≠0:=(fr.d_facts j).2.1
  have hdim:Module.finrank K (dotLin (fr.drow j)).ker=2:=by
    have hn:dotLin (fr.drow j)≠0:=by intro he;exact hrow (dotLin_injective (by simpa using he))
    have hh:=nonzeroForm_ker_finrank (dotLin (fr.drow j)) hn
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
    omega
  apply sharp_planeCapacity fr.minimal.1.rotate.rotate (by simp) (by simp) (by simp) hI _ hdim
  intro i hi
  exact (wRow_eq_zero_iff fr.T _ i).mp (fr.ann_zero hs i j (Finset.mem_filter.mp hi).2)

/-- Literal W columns annihilated by two independent d axes form a
one-dimensional point-bank, with capacity three. -/
theorem pair_wrow_cap (hI:Fintype.card I≤21) (i j:Fin (s.size d)) (hn:i≠j)
    (J:Finset I) (h1:∀x∈J,wRow fr.T (fr.drow i) x=0) (h2:∀x∈J,wRow fr.T (fr.drow j) x=0):J.card≤3:=by
  classical
  let e:Fin 2→Fin (s.size d):=![i,j]
  have he:Function.Injective e:=by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [e,eq_comm]
  have hr:=fr.d_pair_independent hI e he
  let H:=laneAnnihilator (Submodule.span K (Set.range (fun u=>fr.drow (e u))))
  have hdim:Module.finrank K H=1:=by
    have hh:=annihilator_dimension (fun u=>fr.drow (e u)) hr
    change Module.finrank K H + 2 = 3 at hh
    omega
  have hne:H≠⊥:=by intro he;rw [he] at hdim;simp at hdim
  obtain ⟨w,hwH,hw⟩:=(Submodule.ne_bot_iff H).mp hne
  have hH:K∙w=H:=Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwH) (by rw [hdim,finrank_span_singleton hw])
  apply strong_pointCapacity fr.minimal.1.rotate.rotate (by simp) (by simp) (by simp) hI w hw J
  intro x hx
  have hz:∀u,wRow fr.T (fr.drow (e u)) x=0:=by
    intro u;fin_cases u
    · exact h1 x hx
    · exact h2 x hx
  have hW:=fr.w_column_annihilator (fun u=>fr.drow (e u)) x hz
  change fr.T.W x∈columnBank H at hW
  change fr.T.W x∈pointBank w
  simpa [pointBank,hH] using hW


end AnnPhysicalFrame
end M3Graph
