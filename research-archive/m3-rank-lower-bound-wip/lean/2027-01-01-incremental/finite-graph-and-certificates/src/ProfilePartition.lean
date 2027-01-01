import Profiles
namespace M3Graph
def sortedProfiles : List Counts :=
  [⟨2,2,2⟩,⟨2,2,3⟩,⟨2,3,3⟩,⟨3,3,3⟩,
   ⟨2,2,4⟩,⟨2,3,4⟩,⟨2,4,4⟩,⟨3,3,4⟩,⟨3,4,4⟩,⟨4,4,4⟩,
   ⟨2,2,5⟩,⟨2,3,5⟩,⟨2,4,5⟩,⟨2,5,5⟩,⟨3,3,5⟩,⟨3,4,5⟩,⟨3,5,5⟩,
   ⟨4,4,5⟩,⟨4,5,5⟩,⟨5,5,5⟩]

def profileCheck : Bool :=
  (List.range 6).all fun a =>
    (List.range 6).all fun b =>
      (List.range 6).all fun c =>
        if 2≤a ∧ a≤b ∧ b≤c ∧ c≤5 then sortedProfiles.contains ⟨a,b,c⟩ else true

theorem profileCheck_exact : profileCheck=true := by decide

theorem sortedProfile_complete (s : Counts)
    (h : 2≤s.a ∧ s.a≤s.b ∧ s.b≤s.c ∧ s.c≤5) : s∈sortedProfiles := by
  have ha : s.a<6 := by omega
  have hb : s.b<6 := by omega
  have hc : s.c<6 := by omega
  have ha' := List.all_eq_true.mp profileCheck_exact s.a (List.mem_range.mpr ha)
  have hb' := List.all_eq_true.mp ha' s.b (List.mem_range.mpr hb)
  have hc' := List.all_eq_true.mp hb' s.c (List.mem_range.mpr hc)
  have hm : sortedProfiles.contains ⟨s.a,s.b,s.c⟩=true := by simpa [h] using hc'
  cases s
  exact List.contains_iff_mem.mp hm

def residualKeys (s : Counts) : List Graph :=
  if s=ns222 then old222
  else if s=ns223 then old223
  else if s=ns233 then old233
  else if s=ns333 then old333
  else []

end M3Graph
