import OrbitCover
namespace M3Graph

def abMove (s : Counts) (m : Nat) (pa pb : List Nat) : Nat :=
  (Graph.relabel s ⟨m,0,0⟩ [0,1,2] (pa,pb,[])).ab
theorem abMove_relabel (s : Counts) (g : Graph) (pa pb pc : List Nat) :
    (g.relabel s [0,1,2] (pa,pb,pc)).ab = abMove s g.ab pa pb := rfl

def abMin (s : Counts) (m : Nat) : Nat :=
  (perms s.a).foldl (fun best pa =>
    (perms s.b).foldl (fun best pb => min best (abMove s m pa pb)) best) m

def abReps (s : Counts) : List Nat :=
  (List.range (2^(s.a*s.b))).filter fun m => abMin s m == m

def abCheck (s : Counts) (R : List Nat) : Bool :=
  (List.range (2^(s.a*s.b))).all fun m =>
    (perms s.a).any fun pa => (perms s.b).any fun pb =>
      R.contains (abMove s m pa pb)

theorem ab_normalize (s : Counts) (g : Graph) (R : List Nat)
    (hb : g.bounded s = true) (hc : abCheck s R = true)
    (hi : [0,1,2] ∈ axisPerms s) (hp : List.range s.c ∈ perms s.c) :
    ∃ h ∈ g.orbit s, h.ab ∈ R := by
  have hbd : g.ab < 2^(s.a*s.b) ∧ g.bc<2^(s.b*s.c) ∧ g.ca<2^(s.c*s.a) := of_decide_eq_true hb
  have h1 := List.all_eq_true.mp hc g.ab (List.mem_range.mpr hbd.1)
  rcases List.any_eq_true.mp h1 with ⟨pa,hpa,h2⟩
  rcases List.any_eq_true.mp h2 with ⟨pb,hpb,h3⟩
  let pc := List.range s.c
  let h := g.relabel s [0,1,2] (pa,pb,pc)
  refine ⟨h,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨[0,1,2],hi,?_⟩
    apply List.mem_map.mpr
    refine ⟨(pa,pb,pc),?_,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨pa,hpa,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨pb,hpb,?_⟩
    exact List.mem_map.mpr ⟨pc,hp,rfl⟩
  · change (g.relabel s [0,1,2] (pa,pb,pc )).ab ∈ R
    rw [abMove_relabel]
    exact List.contains_iff_mem.mp h3

theorem lift_ab_cover (s : Counts) (g : Graph) (R : List Graph) (abR : List Nat)
    (hb : g.bounded s = true) (hc : abCheck s abR = true)
    (hi : [0,1,2] ∈ axisPerms s) (hp : List.range s.c ∈ perms s.c)
    (p : Graph → Prop) (ha : ∀ h ∈ g.orbit s, p h)
    (localCover : ∀ h, h.bounded s = true → h.ab ∈ abR → p h →
      ∃ k ∈ R, RelabelEquiv s h k) :
    ∃ k ∈ R, RelabelEquiv s g k := by
  rcases ab_normalize s g abR hb hc hi hp with ⟨h,hh,hreps⟩
  rcases localCover h (Graph.orbit_bounded s g h hh) hreps (ha h hh) with ⟨k,hk,he⟩
  exact ⟨k,hk,.trans (.step hh) he⟩

end M3Graph
