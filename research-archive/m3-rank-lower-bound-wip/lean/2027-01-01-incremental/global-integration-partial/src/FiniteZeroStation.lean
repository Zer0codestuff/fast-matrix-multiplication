import DyadMDS

/-! Zero-free finite-dyad selector atomization with no MDS assumption:
it is derived from the five-code dimension using Hopf and rank cuts.
The five/six bound and group realization/classification are explicit. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I J R:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]
variable [Fintype J] [DecidableEq J] [Fintype R]

theorem finite_zero_station_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hp:Fintype.card P=3) (hq:Fintype.card Q=3) (hr:Fintype.card R=3)
    (hpoint:PointCapacity T)
    (a:J→P→K) (d:J→R→K) (ha:∀ j,a j≠0) (hd:∀ j,d j≠0)
    (hDistinct:∀ j k,j≠k→Matrix.vecMulVec (a k) (d k)∉K∙Matrix.vecMulVec (a j) (d j))
    (hz:∀ x:P→K,∀ y:R→K,x≠0→y≠0→evalBank a x*evalBank d y≠0)
    (group:I→Option J) (weight:I→K)
    (hreal:∀ φ:Module.Dual K (Matrix P R K),∃ C:Matrix P S K,
      T.gamma C=groupDyadWord group weight (fun j=>Matrix.vecMulVec (a j) (d j)) φ)
    (hactive:∀ j,∃ i,group i=some j ∧ weight i≠0)
    (htype:∀ j,LowGroup T group a j ∨ HighGroup T group j)
    (hJ:Fintype.card J≤6)
    (hspan:Module.finrank K (Submodule.span K
      (Set.range fun j=>Matrix.vecMulVec (a j) (d j)))=5) :
    ∃ G:Finset I,CAtom T G := by
  have he:Module.finrank K (dyadCode a d)=5 := by rw [dyadCode_rank_eq_span,hspan]
  obtain ⟨hsepA,_,haRank,hdRank⟩:=zeroFree_dyad_MDS a d hp hr he ha hd hDistinct hz
  have hcard5 : 5≤Fintype.card J := by
    have hh:=finrank_range_le_card (R:=K) (fun j=>Matrix.vecMulVec (a j) (d j))
    change Module.finrank K (Submodule.span K (Set.range fun j=>Matrix.vecMulVec (a j) (d j)))≤Fintype.card J at hh
    rw [hspan] at hh
    exact hh
  exact finite_dyad_selector_atom hm hq hpoint a d ha (fun j k h=>hsepA k j (Ne.symm h))
    group weight hreal hactive htype (by omega) hspan haRank hdRank

#print axioms finite_zero_station_atom
end M3Integration
