import OrbitCover
open M3Graph
set_option maxRecDepth 500000
set_option maxHeartbeats 0
set_option exponentiation.threshold 300000
theorem check222_exact :
    acceptWord ns222 &&& (BExp.full (2^bits ns222) ^^^ keyMask (orbitKeys ns222 old222)) = 0 := by
  decide
theorem cover222_exact (g : Graph) (hb : g.bounded ns222 = true)
    (ha : acceptKey ns222 (g.key ns222) = true) :
    ∃ h ∈ old222, RelabelEquiv ns222 g h :=
  orbit_key_cover _ _ _ hb (certified_cover _ _ check222_exact _ (g.key_bound _ hb) ha)
#print axioms check222_exact
#print axioms cover222_exact
