import HighEmptyFive
import ProfilePartition
import HighCanonNormalize
import NormalizedCoverage
import HighAtom225
import HighAtom235
import HighAtom245
import HighAtom335
import HighAtom345
namespace M3Graph

/-- All ten max-count-five profiles are excluded by exact finite reflection
after literal row normalization. The hypotheses are only the geometric
incidence predicates. -/
theorem max5_broad_exclusion (s : Counts) (g : Graph)
    (hcount : 2≤s.a ∧ s.a≤s.b ∧ s.b≤s.c ∧ s.c=5)
    (hready : HighRowReady s g)
    (hhigh : ∀ h∈g.orbit s, acceptKey s (h.key s)=true) : False := by
  have hs:=sortedProfile_complete s ⟨hcount.1,hcount.2.1,hcount.2.2.1,by omega⟩
  have hc:s.c=5:=hcount.2.2.2
  simp [sortedProfiles] at hs
  rcases hs with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s; simp at hc
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows25_cover
    have hf:=HighAtom225_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows25_cover
    have hf:=HighAtom235_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows25_cover
    have hf:=HighAtom245_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows25_cover
    have hf:=HighAtom255_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows35_cover
    have hf:=HighAtom335_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows35_cover
    have hf:=HighAtom345_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows35_cover
    have hf:=HighAtom355_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows45_cover
    have hf:=HighAtom445_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows45_cover
    have hf:=HighAtom455_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
  · subst s
    obtain ⟨j,hj,hc⟩:=high_graph_normalized _ g hready canonRows55_cover
    have hf:=HighAtom555_cover j hc
    have ht:=hhigh j hj
    simp [ht] at hf
#print axioms max5_broad_exclusion
end M3Graph
