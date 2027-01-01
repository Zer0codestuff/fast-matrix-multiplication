import BMixedTerminalPack
import BZeroLinearCompletePack


/- SOURCE R09MixedCertified.lean -/
namespace M3Graph.R09Loc
variable {K:Type*} [Field K] [IsAlgClosed K]
/-- The literal mixed-degenerate terminal with the already kernel-checked
finite affine/basis certificate installed locally, no class premise. -/
theorem literal_mixed_shear_impossible_checked (q r:K) (hq1:q≠1) (hr1:r≠1):
    ¬LiteralHold 1 q r 0 0 (1-r):=by
  letI:M3R09Linear.LinearCertificate:=M3R09Linear.fullLinearCertificate
  exact literal_mixed_shear_impossible q r hq1 hr1
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literal_mixed_shear_impossible_checked
#check @M3Graph.R09Loc.literal_mixed_shear_impossible_checked
