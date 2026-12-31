import Support
import TupleCount

namespace Tuza

open Finset

/-- The nonzero ordinary vertices from original classes 1,...,k are exactly
   the ordered bank positions. -/
def bankVertex {k : ℕ} (a : BankIndex k) : Vertex k := ⟨a.1.succ,a.2.succ⟩

theorem bankVertex_injective (k : ℕ) : Function.Injective (@bankVertex k) := by
  intro a b h
  cases a with
  | mk i x =>
    cases b with
    | mk j y =>
      have hi : i = j := Fin.succ_injective k (congrArg Sigma.fst h)
      subst j
      have hy : x.succ = y.succ := (Sigma.mk.inj_iff.mp h).2.eq
      have hx : x = y := Fin.succ_injective _ hy
      subst y
      rfl

/-- A special-role transversal uses a_1 and one ordinary vertex from each
   other original class. -/
def bankRoleT {k : ℕ} (t : Pick k) : Transversal k :=
  Fin.cases (motive := fun i : Fin (k+1) => Fin (i.val+2)) 0 (fun i => (t i).succ)

@[simp] theorem bankRoleT_zero {k : ℕ} (t : Pick k) : bankRoleT t 0 = 0 := by
  rfl

@[simp] theorem bankRoleT_succ {k : ℕ} (t : Pick k) (i : Fin k) : bankRoleT t i.succ = (t i).succ := by
  simp [bankRoleT]

theorem bankRoleT_valid {k : ℕ} (t : Pick k) : valid (bankRoleT t) := by
  left
  intro i j hi hj
  have hz (a : Fin (k+1)) (h : bankRoleT t a = 0) : a = 0 := by
    rcases Fin.eq_zero_or_eq_succ a with h'|⟨b,h'⟩
    · exact h'
    · subst a
      simp at h
  exact (hz i hi).trans (hz j hj).symm

theorem bankRoleT_ne_zero {k : ℕ} (hk : 2 ≤ k) (t : Pick k) : bankRoleT t ≠ zeroT k := by
  intro h
  let j : Fin k := ⟨0,by omega⟩
  have he := congrFun h j.succ
  simp [zeroT] at he

/-- Literal equality of the special-role edge image and its bank-link form. -/
theorem bankRole_edge {k n : ℕ} {C : Finset (Fin n)} (f : Vertex k → Fin n) (b : Bank k C)
    (hb : ∀ a, (b a).val = f (bankVertex a)) (t : Pick k) :
    (edgeOf (bankRoleT t)).image f = insert (f ⟨0,0⟩) (bankEdge b t) := by
  classical
  ext v
  rw [edgeOf,Finset.image_image,Finset.mem_image,Finset.mem_insert,bankEdge,Finset.mem_image]
  constructor
  · rintro ⟨i,-,h⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl|⟨j,rfl⟩
    · left
      simpa only [Function.comp_apply,bankRoleT_zero] using h.symm
    · right
      exact ⟨j,mem_univ _,by rw [hb]; simpa only [Function.comp_apply,bankRoleT_succ,bankVertex] using h⟩
  · rintro (h|⟨j,-,h⟩)
    · exact ⟨0,mem_univ _,by simpa only [Function.comp_apply,bankRoleT_zero] using h.symm⟩
    · refine ⟨j.succ,mem_univ _,?_⟩
      rw [hb] at h
      simpa only [Function.comp_apply,bankRoleT_succ,bankVertex] using h

/-- Every distinct tuple has an old shadow pair, a low common neighbor, or
   a vertex in the union of actual core-bank supports. -/
theorem cover_eligible {k n : ℕ} (hk : 2 ≤ k) {H : Finset (Finset (Fin n))}
    (hH : @Saturated k n H) (C : Finset (Fin n))
    (t : Fin (k+1) → Fin n) (hti : Function.Injective t) :
    (∃ i j, i ≠ j ∧ shadow H (t i) (t j)) ∨
    (∃ i j v, i ≠ j ∧ shadow H v (t i) ∧ shadow H v (t j) ∧ v ∉ C) ∨
    ∃ i, t i ∈ @eligible k n H C := by
  classical
  by_cases ha : ∃ i j, i ≠ j ∧ shadow H (t i) (t j)
  · exact Or.inl ha
  right
  by_cases hb : ∃ i j v, i ≠ j ∧ shadow H v (t i) ∧ shadow H v (t j) ∧ v ∉ C
  · exact Or.inl hb
  right
  obtain ⟨f,hfi,hE,hf⟩ := special_witness hk hH t hti ha
  have role_in (a : Fin (k+1)) : f ⟨a,0⟩ ∈ Finset.univ.image t := by
    rw [← hE]
    exact Finset.mem_image_of_mem _ ((mem_edgeOf _ _).2 rfl)
  have hor (i : Fin (k+1)) (v : Fin (i.val+1)) : f ⟨i,v.succ⟩ ∈ C := by
    let S : Finset (Fin (k+1)) := Finset.univ.erase i
    have hcard : S.card = k := by simp [S]
    obtain ⟨a,ha,b,hb',hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hai : i ≠ a := (Finset.mem_erase.mp ha).1.symm
    have hbi : i ≠ b := (Finset.mem_erase.mp hb').1.symm
    obtain ⟨p,-,hp⟩ := Finset.mem_image.mp (role_in a)
    obtain ⟨q,-,hq⟩ := Finset.mem_image.mp (role_in b)
    have hpq : p ≠ q := by
      intro heq
      subst q
      exact hab (congrArg Sigma.fst (hfi (hp.symm.trans hq)))
    by_contra hno
    apply hb
    refine ⟨p,q,f ⟨i,v.succ⟩,hpq,?_,?_,hno⟩
    · rw [hp]
      exact ordinary_adj_role hk hfi hf i a hai v
    · rw [hq]
      exact ordinary_adj_role hk hfi hf i b hbi v
  let b : Bank k C := fun a => ⟨f (bankVertex a),hor a.1.succ a.2⟩
  have hbi : Function.Injective b := by
    intro a b' h
    apply bankVertex_injective k
    apply hfi
    exact congrArg Subtype.val h
  have hbval : ∀ a, (b a).val = f (bankVertex a) := fun _ => rfl
  have hvs : f ⟨0,0⟩ ∈ bankSupport H b := by
    simp only [bankSupport,hbi,ite_eq_left,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro a h
      have hv := hfi (h.trans (hbval a))
      exact Fin.succ_ne_zero a.1 (congrArg Sigma.fst hv).symm
    · intro p
      rw [← bankRole_edge f b hbval p]
      exact hf _ (bankRoleT_valid p) (bankRoleT_ne_zero hk p)
  obtain ⟨i,-,hi⟩ := Finset.mem_image.mp (role_in 0)
  refine ⟨i,?_⟩
  rw [hi]
  exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hvs⟩

/-- The edge count is positive for any saturated host with at least r vertices. -/
theorem saturated_card_pos {k n : ℕ} (hk : 2 ≤ k) (hn : k+1 ≤ n) {H : Finset (Finset (Fin n))}
    (hH : @Saturated k n H) : 0 < H.card := by
  classical
  by_contra hz
  have hempty : H = ∅ := Finset.card_eq_zero.mp (by omega)
  let t : Fin (k+1) → Fin n := Fin.castLE hn
  let e := Finset.univ.image t
  have hecard : e.card = k+1 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hn)]
    simp
  obtain ⟨f,hfi,hf⟩ := hH.2.2 e hecard (by simp [hempty])
  let a : Fin (k+1) := 0
  let s := oneRole a
  have h0 := contains_valid hf (valid_zero k)
  have hs := contains_valid hf (Or.inl (oneRole_sparse a))
  have h0' : (edgeOf (zeroT k)).image f = e := by simpa [hempty] using h0
  have hs' : (edgeOf s).image f = e := by simpa [hempty,s] using hs
  exact oneRole_ne_zero hk a (edgeOf_injective ((Finset.image_inj hfi).1 (hs'.trans h0'.symm)))

/-- The exact natural-power exponent obstruction, with arity k+1. -/
theorem saturation_lower_power_k {k n : ℕ} (hk : 2 ≤ k) (hn : k+1 ≤ n)
    (H : Finset (Finset (Fin n))) (hH : @Saturated k n H) :
    n^(2*bankSize k+1) ≤ (1000*(k+1)^6*H.card)^(2*bankSize k) := by
  classical
  let J := shadow H
  let C := highCore (k+1) H.card J
  let Q := @eligible k n H C
  have hL : 1 ≤ bankSize k := by
    have : Nonempty (BankIndex k) := ⟨⟨⟨0,by omega⟩,0⟩⟩
    exact Fintype.card_pos
  apply tuple_cover_power (r:=k+1) (n:=n) (m:=H.card) (L:=bankSize k)
    (by omega) hn (saturated_card_pos hk hn hH) hL J Q
  · exact shadow_degree_sum hH.1
  · exact eligible_card hH.2.1 C
  · exact cover_eligible hk hH C

/-- Full all-r statement: the literal forbidden pattern with local density one
   has every ordinary saturated n-vertex host satisfying the integer-power
   inequality equivalent to the claimed real lower bound. -/
theorem saturation_lower_power {r n : ℕ} (hr : 3 ≤ r) (hn : r ≤ n)
    (H : Finset (Finset (Fin n))) (hH : @Saturated (r-1) n H) :
    n^(r*(r+1)-1) ≤ (1000*r^6*H.card)^(r*(r+1)-2) := by
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1,by omega⟩
  have h := saturation_lower_power_k (k:=k) (by omega) hn H (by simpa using hH)
  rw [bankSize_twice] at h
  have he : (k+1)*(k+2)-2+1 = (k+1)*(k+2)-1 := by
    have hh : 2 ≤ (k+1)*(k+2) := by nlinarith
    omega
  rw [he] at h
  exact h

/-- The same explicit pattern's local density for arbitrary arity r>=3. -/
theorem local_density_one_r {r : ℕ} (hr : 3 ≤ r) :
    localDensity (pattern (r-1)) (pattern_nonempty (r-1)) = 1 :=
  local_density_one (r-1) (by omega)

#print axioms Tuza.local_density_one_r
#print axioms Tuza.saturation_lower_power

end Tuza
