import HighStrict
import ABNormalize
namespace M3Graph

theorem permsFuel_sound (xs ys : List Nat) (n : Nat)
    (hlen : xs.length=n) (hy : ys ∈ permsFuel xs n) : ys.Perm xs := by
  induction n generalizing xs ys with
  | zero =>
    have hx := List.length_eq_zero_iff.mp hlen
    have he : ys=[] := by simpa [permsFuel] using hy
    subst ys
    subst xs
    exact .refl _
  | succ n ih =>
    rcases List.mem_flatMap.mp hy with ⟨x,hx,hy⟩
    rcases List.mem_map.mp hy with ⟨zs,hz,he⟩
    subst ys
    have hl : (xs.erase x).length=n := by rw [List.length_erase_of_mem hx,hlen]; omega
    exact (List.Perm.cons x (ih _ _ hl hz)).trans (List.perm_cons_erase hx).symm

theorem permsFuel_complete (xs ys : List Nat) (n : Nat)
    (hlen : xs.length=n) (hp : ys.Perm xs) : ys ∈ permsFuel xs n := by
  induction n generalizing xs ys with
  | zero =>
    have hy : ys.length=0 := hp.length_eq.trans hlen
    have he := List.length_eq_zero_iff.mp hy
    simp [he,permsFuel]
  | succ n ih =>
    cases ys with
    | nil =>
      have hh := hp.length_eq
      simp [hlen] at hh
    | cons x zs =>
      have hx : x∈xs := hp.mem_iff.mp (by simp)
      have hl : (xs.erase x).length=n := by rw [List.length_erase_of_mem hx,hlen]; omega
      have hpt : zs.Perm (xs.erase x) := (List.cons_perm_iff_perm_erase.mp hp).2
      apply List.mem_flatMap.mpr
      exact ⟨x,hx,List.mem_map.mpr ⟨zs,ih _ _ hl hpt,rfl⟩⟩

theorem perms_sound (n : Nat) {p : List Nat} (h : p∈perms n) :
    p.Perm (List.range n) :=
  permsFuel_sound _ _ _ (by simp) h
theorem perms_complete (n : Nat) {p : List Nat} (h : p.Perm (List.range n)) :
    p∈perms n :=
  permsFuel_complete _ _ _ (by simp) h
theorem axisPerms_sound (s : Counts) (p : List Nat) (h : p∈axisPerms s) :
    p.Perm axes ∧ ∀ i∈axes, s.size i=s.size (permAxis p i) := by
  have hp := List.mem_filter.mp h
  exact ⟨permsFuel_sound _ _ _ (by decide) hp.1,
    fun i hi => by simpa using List.all_eq_true.mp hp.2 i hi⟩

theorem permutations_sound (s : Counts) (p : List Nat × List Nat × List Nat)
    (h : p∈permutations s) :
    p.1.Perm (List.range s.a) ∧ p.2.1.Perm (List.range s.b) ∧ p.2.2.Perm (List.range s.c) := by
  unfold permutations at h
  rcases List.mem_flatMap.mp h with ⟨a,ha,h1⟩
  rcases List.mem_flatMap.mp h1 with ⟨b,hb,h2⟩
  rcases List.mem_map.mp h2 with ⟨c,hc,hp⟩
  subst p
  exact ⟨perms_sound _ ha,perms_sound _ hb,perms_sound _ hc⟩

theorem rowsOK_perm (c : Nat) {L L' : List Nat} (hp : L.Perm L') :
    rowsOK c L = rowsOK c L' := by
  unfold rowsOK
  have hf : ∀ f : Nat → Bool, (L.filter f).length=(L'.filter f).length :=
    fun f => (hp.filter f).length_eq
  congr 1
  · congr
    funext j
    rw [hf]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro h m hm
      rw [← hf]
      exact h m (hp.mem_iff.mpr hm)
    · intro h m hm
      rw [hf]
      exact h m (hp.mem_iff.mp hm)

theorem sort_hits (n c : Nat) (L : List Nat)
    (hlen : L.length=n) (hm : ∀ m∈L,m∈hitMasks c) (hc : rowsOK c L=true) :
    L.mergeSort (·≤·) ∈ hitRows n c := by
  have hp := List.mergeSort_perm L (fun a b : Nat => decide (a≤b))
  apply hitRows_complete n c
  · exact hp.length_eq.trans hlen
  · intro x hx
    exact hm x (hp.mem_iff.mp hx)
  · exact List.pairwise_mergeSort' (r := (·≤· : Nat→Nat→Prop)) _
  · exact (rowsOK_perm c hp).trans hc

def hitCanonCheck (n c : Nat) : Bool :=
  (hitRows n c).all fun A =>
    (perms c).any fun p => (canonHitRows n c).contains (permRows p A)

theorem hitCanon_normalize (n c : Nat) (A : List Nat)
    (hA : A∈hitRows n c) (hc : hitCanonCheck n c=true) :
    ∃ p, p.Perm (List.range c) ∧ permRows p A∈canonHitRows n c := by
  rcases List.any_eq_true.mp (List.all_eq_true.mp hc A hA) with ⟨p,hp,hh⟩
  exact ⟨p,perms_sound c hp,List.contains_iff_mem.mp hh⟩

end M3Graph
