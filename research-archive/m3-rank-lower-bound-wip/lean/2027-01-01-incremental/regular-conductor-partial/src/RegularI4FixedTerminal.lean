import RegularI4FixedChartQ5
/-! Full fixed-plane I4 regular exclusion: the exact chart profile
leaves only partial product rank five or six; neither is possible. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem LowAtomNormalizedSource.semi_I4_fixed_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta) (hCross:FixedCrossAxesGeneric T eta)
    (hd:Module.finrank K (T.conductorD eta)=2) (he:Module.finrank K (T.conductorE eta)=4) (ht:Module.finrank K (T.secondZ eta)=1)
    (c:RegularGaugeChart T eta) (r:RegularResponseRows c.hExact eta c.z regularSemiPlane rankOneDiagonalUnit)
    (h4:((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2))ᶜ).card=4)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hbank:∀ i∉regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2),(T.gaugePS c.L c.Li c.R c.Ri).U i∈columnBank H)
    (hLaw:FixedI4LawOnChart (T.gaugePS c.L c.Li c.R c.Ri) eta (regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 2)) (unitVec 2)):False:=by
  let T':=T.gaugePS c.L c.Li c.R c.Ri
  let G:=regularOutside T' eta (unitVec 2)
  let q:=Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))
  have hq:5≤q∧q≤6:=src.semi_I4_q_range hd he ht c r h4
  by_cases h5:q=5
  · exact src.semi_I4_fixed_q5_impossible hgen hCross hd he ht c r h4 H hH hbank hLaw h5
  · have h6:q=6:=by omega
    exact src.semi_I4_fixed_q6_impossible hgen hd he ht c r h4 H hH hbank h6

theorem LowAtomNormalizedSource.jordan_I4_fixed_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {eta u0:Fin 3→K}
    (src:LowAtomNormalizedSource T eta u0) (hgen:FixedAxesGeneric T eta) (hCross:FixedCrossAxesGeneric T eta)
    (hd:Module.finrank K (T.conductorD eta)=2) (he:Module.finrank K (T.conductorE eta)=4) (ht:Module.finrank K (T.secondZ eta)=1)
    (c:RegularGaugeChart T eta) (r:RegularResponseRows c.hExact eta c.z 1 rankOneJordanUnit)
    (h4:((regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0))ᶜ).card=4)
    (H:Submodule K (Fin 3→K)) (hH:Module.finrank K H≤2)
    (hbank:∀ i∉regularOutside (T.gaugePS c.L c.Li c.R c.Ri) eta (unitVec 0),(T.gaugePS c.L c.Li c.R c.Ri).U i∈columnBank H):False:=by
  let T':=T.gaugePS c.L c.Li c.R c.Ri
  let G:=regularOutside T' eta (unitVec 0)
  let q:=Module.finrank K (productSpan (partialMaskBank T' eta G) (partialSecondConductor T' eta G))
  have hq:5≤q∧q≤6:=src.jordan_I4_q_range hd he ht c r h4
  by_cases h5:q=5
  · exact src.jordan_I4_fixed_q5_impossible hgen hCross hd he ht c r h4 H hH hbank h5
  · have h6:q=6:=by omega
    exact src.jordan_I4_fixed_q6_impossible hgen hd he ht c r h4 H hH hbank h6

#print axioms LowAtomNormalizedSource.semi_I4_fixed_impossible
#print axioms LowAtomNormalizedSource.jordan_I4_fixed_impossible
end M3Atoms
