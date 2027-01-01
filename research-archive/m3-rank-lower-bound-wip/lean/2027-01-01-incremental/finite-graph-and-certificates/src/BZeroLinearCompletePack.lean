import BZeroStoredCombinedPack
import BZeroTraceCombinedPack
import BZeroBasisCombinedPack
import BR09LinearWitnessPack


/- SOURCE R09LinearComplete.lean -/
namespace M3R09Linear
/-- The concrete certificate is derived only after all kernel checks.
It is an ordinary theorem, never an assumed or global instance. -/
theorem fullLinearCertificate:LinearCertificate:=
  ⟨storedCheck_all,certCheck_all,basisCheck_all⟩
end M3R09Linear
#print axioms M3R09Linear.fullLinearCertificate
