import GraphFinalPhysicalTransport


/- SOURCE ResidualProfileAssembly.lean -/
namespace M3Graph
open M3Foundation M3Native M3Atoms M3Integration
universe u
variable {I:Type u} [Fintype I]
/-- Conditional leaf interface, restricted precisely to the certified
canonical residual list for one fixed count profile. This is not a
new axiom; the four proof arguments below must be supplied by the actual
local algebraic terminals. -/
def ProfileKeyExclusion (I:Type u) [Fintype I] (s:Counts) (keys:List Graph) : Prop :=
  ∀ (L:Type u) [Field L] [IsAlgClosed L] [DecidableEq I]
    (T:M3Tape L I) (N:PhysicalNumbering T s),
    T.IsMinimal → Fintype.card I=21 → N.family.graph∈keys → False
/-- Once all four profile-specific terminals are proved, this finite
assembly discharges the residual interface of GraphFinalPhysicalTransport.
It is intentionally conditional, not a rank lower-bound theorem. -/
theorem residualPhysicalExclusion_of_profiles
    (e222:ProfileKeyExclusion I ns222 old222)
    (e223:ProfileKeyExclusion I ns223 old223)
    (e233:ProfileKeyExclusion I ns233 old233)
    (e333:ProfileKeyExclusion I ns333 old333) : ResidualPhysicalExclusion I:=by
  intro L fL hL dI T s N h21 hm hg
  have hmin:T.IsMinimal:=exact_length21_minimal hm.1 (by decide) (by decide) (by decide) h21.le
  by_cases h222:s=ns222
  · subst s
    have hkeys:residualKeys ns222=old222:=by decide
    rw [hkeys] at hg
    exact e222 L T N hmin h21 hg
  by_cases h223:s=ns223
  · subst s
    have hkeys:residualKeys ns223=old223:=by decide
    rw [hkeys] at hg
    exact e223 L T N hmin h21 hg
  by_cases h233:s=ns233
  · subst s
    have hkeys:residualKeys ns233=old233:=by decide
    rw [hkeys] at hg
    exact e233 L T N hmin h21 hg
  by_cases h333:s=ns333
  · subst s
    have hkeys:residualKeys ns333=old333:=by decide
    rw [hkeys] at hg
    exact e333 L T N hmin h21 hg
  simp [residualKeys,h222,h223,h233,h333] at hg
end M3Graph
#print axioms M3Graph.residualPhysicalExclusion_of_profiles
#check @M3Graph.residualPhysicalExclusion_of_profiles
