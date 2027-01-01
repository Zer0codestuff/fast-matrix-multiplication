import R776FiveNoSelector
import R776FiveRelation
import FiveProbe627
import PlaneFiveHyperplane730
import PlaneSmallRank730

noncomputable section
namespace M3Critical776
open M3Low627 M3Weighted233 M3Single222 M3OneMiss M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "Tape" => Tape730 (K:=K)

theorem FiveStation776.probes {T:Tape} (D:FiveStation776 T) (h:T.BrentExact):
    Nonempty (FiveProbe627 T D.S.r ((Finset.univ\D.I₀)\D.S.C)):=by
  classical
  let S:=D.S
  have hplane:∀i∈D.I₀,wRow T S.r i=0:=by
    intro i hi
    rw [D.planeEq,mem_planeLabels] at hi
    exact hi
  have hn:∀i∈Finset.univ\D.I₀,wRow T S.r i≠0:=by
    intro i hi hz
    exact (Finset.mem_sdiff.mp hi).2 (by rw [D.planeEq,mem_planeLabels];exact hz)
  have hLJ:S.C⊆Finset.univ\D.I₀:=fun i hi=>Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hiI=>
    Finset.disjoint_left.mp (S.station_disjoint_plane D.I₀ hplane) hi hiI⟩
  have hRank:=plane_small_projected_rank730 h S.r (S.t 0) (S.b 0) S.rNZ (S.tNZ 0) (S.bNZ 0)
    D.I₀ (S.B 0) (by rw [D.card5];omega) (S.Beq 0) (S.Bcard 0) D.missSub (S.miss_orth h D.missDisjoint)
    (fun G hG hAtom=>S.only_old_B_in_plane D.otherHit D.I₀ hplane G hG hAtom)
  obtain ⟨x,y,hx,hy,hsep,h5,h6,hgrow⟩:=exact_five_probe_growth730 h S.a S.r S.aNZ S.rNZ
    D.I₀ S.C D.card5 hplane hn S.Ceq S.Ccard hLJ hRank D.X D.Xold (hLJ D.Xold)
    (D.no_selector h) (D.shared_relation_zero)
  exact ⟨⟨x,y,hx,hy,hsep,h5,h6,hgrow⟩⟩


#print axioms FiveStation776.probes
end M3Critical776
