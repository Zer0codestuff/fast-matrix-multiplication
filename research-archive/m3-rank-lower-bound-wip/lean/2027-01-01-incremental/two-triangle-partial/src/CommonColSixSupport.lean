import PointProjectionBudget

/-! A common-column row-plane native family cannot be supported by
six or fewer labels of an exact length≤21 tape. This handles the
six-label subcase of a zero-star coloop independently of any Gale
rank. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem commonColPlane_support_ge_seven {T:TTape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a:Vec3 K) (ha:a≠0) (R:Submodule K (Vec3 K)) (hR:Module.finrank K R=2)
    (G:Finset I) (hs:supported T G (commonColSlice a R)):7≤G.card:=by
  classical
  let P:=pointBank (Q:=Fin 3) a
  have hl0:LinearIndependent K (fun i:{i//i∈(∅:Finset I)}=>P.mkQ (T.U i.val)):=by
    letI : IsEmpty {i//i∈(∅:Finset I)}:=⟨fun i=>Finset.notMem_empty i.val i.property⟩
    exact linearIndependent_empty_type
  have hmin:=point_projected_native_budget h G ∅ a ha R hs hl0
  rw [hR,Finset.sdiff_empty] at hmin
  by_contra hn
  have h6:G.card=6:=by omega
  have hp:∀i∈G,T.U i∈P:=by
    intro i hi
    by_contra hout
    have hne:P.mkQ (T.U i)≠0:=fun he=>hout ((Submodule.Quotient.mk_eq_zero P).mp he)
    have hl:LinearIndependent K (fun j:{j//j∈({i}:Finset I)}=>P.mkQ (T.U j.val)):=by
      change LinearIndepOn K (fun j:I=>P.mkQ (T.U j)) (({i}:Finset I):Set I)
      simpa using (linearIndepOn_singleton_iff K).mpr hne
    have hb:=point_projected_native_budget h G {i} a ha R hs hl
    have he:G\{i}=G.erase i:=by ext j;simp [and_comm]
    rw [hR,he,Finset.card_erase_of_mem hi,h6] at hb
    omega
  have hcap:=exact_point_capacity3 h hI a ha G hp
  omega

#print axioms commonColPlane_support_ge_seven
end M3TwoTriangle
