import Reflect
namespace M3Graph
def orbitKeys (s : Counts) (R : List Graph) : List Nat :=
  R.flatMap fun g => (g.orbit s).map (Graph.key s)

private theorem fold_mask_lt (L : List β) (f : β → Bool) (idx : β → Nat) (n z : Nat)
    (hz : z < 2^n) (hf : ∀ b ∈ L, idx b < n) :
    L.foldl (fun m x => if f x then m ||| (1 <<< idx x) else m) z < 2^n := by
  induction L generalizing z with
  | nil => exact hz
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    · split
      · apply Nat.or_lt_two_pow hz
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) (hf x (by simp))
      · exact hz
    · intro b hb
      exact hf b (by simp [hb])

private theorem pairIndexBound (s : Counts) (i j : Nat) (ab : Nat × Nat)
    (hm : ab ∈ pairs (vertices s i) (vertices s j)) :
    ab.1 * s.size j + ab.2 < s.size i * s.size j := by
  unfold pairs at hm
  rcases List.mem_flatMap.mp hm with ⟨a,ha,hm2⟩
  rcases List.mem_map.mp hm2 with ⟨b,hb,he⟩
  subst ab
  change a*s.size j+b < _
  have ha' : a < s.size i := List.mem_range.mp ha
  have hb' : b < s.size j := List.mem_range.mp hb
  have hh := Nat.mul_le_mul_right (s.size j) (show a+1 ≤ s.size i by omega)
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

theorem Graph.relabel_bounded (s : Counts) (g : Graph) (ax : List Nat)
    (ps : List Nat × List Nat × List Nat) :
    (g.relabel s ax ps).bounded s = true := by
  apply decide_eq_true
  unfold Graph.relabel
  refine ⟨?_,?_,?_⟩
  all_goals
    apply fold_mask_lt
    · exact Nat.two_pow_pos _
    · intro ab hm
      exact pairIndexBound s _ _ ab hm

theorem Graph.orbit_bounded (s : Counts) (g h : Graph) (hh : h ∈ g.orbit s) :
    h.bounded s = true := by
  rcases List.mem_flatMap.mp hh with ⟨ax,_,hh⟩
  rcases List.mem_map.mp hh with ⟨ps,_,hh⟩
  rw [← hh]
  exact g.relabel_bounded s ax ps

private theorem key_inj_aux (p q a b c d e f : Nat)
    (hb : b < p) (he : e < p) (hc : c < q) (hf : f < q)
    (hk : a*(p*q)+b*q+c = d*(p*q)+e*q+f) :
    a=d ∧ b=e ∧ c=f := by
  have hq : 0 < q := by omega
  have hp : 0 < p := by omega
  have hq' : a*p*q+b*q+c = d*p*q+e*q+f := by simpa [Nat.mul_assoc] using hk
  have hr : (a*p+b)*q+c = (d*p+e)*q+f := by simpa [Nat.add_mul] using hq'
  have hmod := congrArg (· % q) hr
  have hc' : c=f := by
    simpa [Nat.add_mod,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hf] using hmod
  subst f
  have ht : a*p+b = d*p+e := by
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel hr)
  have hmod := congrArg (· % p) ht
  have hb' : b=e := by
    simpa [Nat.add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt he] using hmod
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel ht),rfl,rfl⟩

theorem Graph.key_inj (s : Counts) {g h : Graph} (hg : g.bounded s = true)
    (hh : h.bounded s = true) (hk : g.key s = h.key s) : g=h := by
  have bg : g.ab < 2^(s.a*s.b) ∧ g.bc < 2^(s.b*s.c) ∧ g.ca < 2^(s.c*s.a) := of_decide_eq_true hg
  have bh : h.ab < 2^(s.a*s.b) ∧ h.bc < 2^(s.b*s.c) ∧ h.ca < 2^(s.c*s.a) := of_decide_eq_true hh
  unfold Graph.key at hk
  rw [Nat.pow_add] at hk
  rcases key_inj_aux _ _ _ _ _ _ _ _ bg.2.1 bh.2.1 bg.2.2 bh.2.2 hk with ⟨ha,hb,hc⟩
  cases g
  cases h
  simp_all

theorem Graph.key_bound (s : Counts) (g : Graph) (h : g.bounded s = true) :
    g.key s < 2^bits s := by
  have hb : g.ab < 2^(s.a*s.b) ∧ g.bc < 2^(s.b*s.c) ∧ g.ca < 2^(s.c*s.a) := of_decide_eq_true h
  have hbc := Nat.mul_le_mul_right (2^(s.c*s.a)) (show g.bc+1 ≤ 2^(s.b*s.c) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hbc
  have hA := Nat.mul_le_mul_right (2^(s.b*s.c) * 2^(s.c*s.a))
    (show g.ab+1 ≤ 2^(s.a*s.b) by omega)
  rw [Nat.add_mul,Nat.one_mul] at hA
  unfold Graph.key bits
  simp only [Nat.pow_add]
  rw [Nat.mul_assoc]
  omega

theorem orbit_key_cover (s : Counts) (R : List Graph) (g : Graph)
    (hg : g.bounded s = true) (hk : g.key s ∈ orbitKeys s R) :
    ∃ h ∈ R, RelabelEquiv s g h := by
  rcases List.mem_flatMap.mp hk with ⟨h,hh,hk⟩
  rcases List.mem_map.mp hk with ⟨j,hj,hkey⟩
  have he := Graph.key_inj s hg (Graph.orbit_bounded s h j hj) hkey.symm
  subst j
  exact ⟨h,hh,.symm (.step hj)⟩

end M3Graph
