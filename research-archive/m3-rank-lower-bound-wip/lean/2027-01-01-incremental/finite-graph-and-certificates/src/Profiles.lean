import Slices
import ABNormalize
namespace M3Graph
def ns223 : Counts := ⟨2,2,3⟩
def ns233 : Counts := ⟨2,3,3⟩
def ns333 : Counts := ⟨3,3,3⟩
def old223 : List Graph :=
  [⟨6,29,27⟩,⟨6,30,27⟩,⟨14,14,22⟩,⟨14,30,22⟩,⟨7,30,27⟩,
    ⟨8,47,31⟩,⟨10,39,15⟩,⟨12,55,23⟩]
def old233 : List Graph := [⟨29,238,27⟩]
def old333 : List Graph := [⟨95,473,500⟩,⟨238,238,238⟩]
def ab22 : List Nat := [0,1,3,5,6,7,15]
def ab23 : List Nat := [0,1,3,7,9,10,11,14,15,27,29,31,63]
def ab33 : List Nat := [0,1,3,7,9,10,11,14,15,27,29,31,63,73,74,75,78,79,83,84,85,87,91,93,94,95,118,119,127,219,221,223,238,239,255,511]
def sliceLowCheck (s : Counts) (R : List Graph) (ab : Nat) : Prop :=
  sliceLow s ab &&& (BExp.full (2^suffixBits s) ^^^ keyMask (sliceKeys s ab (orbitKeys s R))) = 0
def slice333Check (ab : Nat) : Prop :=
  slice333 ns333 ab &&& (BExp.full (2^suffixBits ns333) ^^^ keyMask (sliceKeys ns333 ab (orbitKeys ns333 old333))) = 0

theorem low_slice_cover (s : Counts) (R : List Graph) (ab : Nat)
    (hc : sliceLowCheck s R ab) (g : Graph)
    (hb : g.bounded s = true) (hab : g.ab=ab) (ha : lowKey s (g.key s) = true) :
    ∃ h ∈ R, RelabelEquiv s g h :=
  orbit_key_cover s R g hb (slice_cover (sliceLow_bit s ab) (orbitKeys s R) hc g hb hab ha)
theorem slice333_cover (ab : Nat) (hc : slice333Check ab) (g : Graph)
    (hb : g.bounded ns333 = true) (hab : g.ab=ab) (ha : key333 ns333 (g.key ns333) = true) :
    ∃ h ∈ old333, RelabelEquiv ns333 g h :=
  orbit_key_cover ns333 old333 g hb
    (slice_cover (slice333_bit ns333 ab) (orbitKeys ns333 old333) hc g hb hab ha)

end M3Graph
