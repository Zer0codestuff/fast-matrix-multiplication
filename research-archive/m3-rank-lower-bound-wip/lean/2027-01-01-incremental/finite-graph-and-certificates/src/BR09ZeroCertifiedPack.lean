import BR09ZeroTerminalPack
import BZeroLinearCompletePack


/- SOURCE R09ZeroCertified.lean -/
namespace M3Graph.R09Loc
variable {K:Type*} [Field K] [IsAlgClosed K]
/-- The literal zero-shear terminal with the finite witness now internal,
not a certificate class premise. This is not the full R09 exclusion. -/
theorem literal_zero_shear_impossible_checked (p q r:K):¬LiteralHold p q r 0 0 0:=by
  letI:M3R09Linear.LinearCertificate:=M3R09Linear.fullLinearCertificate
  exact literal_zero_shear_impossible p q r
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.literal_zero_shear_impossible_checked
#check @M3Graph.R09Loc.literal_zero_shear_impossible_checked
