import SecantDegree.Partition
import SecantDegree.Power

noncomputable section
namespace SecantDegree
open Finset Equiv
open scoped Classical ComplexConjugate

variable {ι T R : Type} [Fintype ι] [Fintype T] {d : ι → ℕ} {f : Form d T}

abbrev Factors {ι : Type} (d : ι → ℕ) := (i : ι) → Fin (d i) → ℂ

def rankOne (v : Factors d) : Tensor d := fun a => ∏ i, v i (a i)

def ml (f : Form d T) (v : T → Tensor d) : ℂ :=
  ∑ x, f x * ∏ j, v j (fun i => x i j)

def diagonal (f : Form d T) (v : Tensor d) := ml f (fun _ => v)

theorem ml_perm (hf : Diag univ f) (p : Perm T) (v : T → Tensor d) :
    ml f (v ∘ p) = ml f v := by
  refine Fintype.sum_equiv (shuffle (fun _ => p)) _ _ ?_ |>.symm
  intro x
  change f x * _ = f (move (fun _ => p) x) * _
  rw [hf _ (by intro j h; simp at h)]
  exact congrArg (f x * ·) (Equiv.prod_comp p (fun j => v j (fun i => x i j))).symm

theorem ml_span [Fintype R] (hf : Diag univ f) (v : R → Tensor d)
    (hz : ∀ z : R → ℂ, diagonal f (fun a => ∑ i, z i * v i a) = 0) (l : T → R) :
    ml f (v ∘ l) = 0 := by
  let h (s : T → R) := ml f (v ∘ s)
  have he : h = 0 := by
    refine symmetric_test h (fun s p => ml_perm hf p (v ∘ s)) ?_
    intro z
    specialize hz z
    unfold diagonal ml at hz
    simp_rw [Fintype.prod_sum, mul_sum] at hz
    rw [sum_comm] at hz
    rw [← hz]
    apply sum_congr rfl
    intro s _
    unfold h ml
    rw [sum_mul]
    exact sum_congr rfl fun x _ => by rw [prod_mul_distrib]; simp [Function.comp_apply]; ring
  exact congrFun he l

private def signature (l : T → R) (x : Word d T) (a : ι × T) :
    Σ i, R × Fin (d i) := ⟨a.1,l a.2,x a.1 a.2⟩

omit [Fintype ι] in
private theorem matching (l : T → R) (x y : Word d T) (p : Perm (ι × T))
    (h : ∀ j, signature l y (p j) = signature l x j) :
    ∃ q : ι → Perm T, (∀ i j, l (q i j) = l j) ∧ move q y = x := by
  have fst (i j) : (p (i,j)).1 = i := congrArg Sigma.fst (h (i,j))
  let a (i : ι) (j : T) := (p (i,j)).2
  have e (i j) : p (i,j) = (i,a i j) := Prod.ext (fst i j) rfl
  have inj (i) : Function.Injective (a i) := by
    intro j k hj
    exact congrArg Prod.snd (p.injective (by rw [e,e,hj] : p (i,j) = p (i,k)))
  let q (i) := Equiv.ofBijective (a i)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj i,rfl⟩)
  have he (i j) : (l (a i j),y i (a i j)) = (l j,x i j) := by
    have hh := h (i,j)
    rw [e] at hh
    exact Sigma.mk.inj_iff.mp hh |>.2 |> eq_of_heq
  exact ⟨q,fun i j => congrArg Prod.fst (he i j),
    funext fun i => funext fun j => congrArg Prod.snd (he i j)⟩

theorem pure_test (l : T → R) (g : Form d T)
    (hg : ∀ q : ι → Perm T, (∀ i j, l (q i j) = l j) → ∀ x, g (move q x) = g x)
    (hz : ∀ v : R → Factors d, ml f (fun j => rankOne (v (l j))) = 0) :
    dot g f = 0 := by
  refine power_test (signature l) f (fun x => conj (g x)) ?_ ?_
  · rintro x y ⟨p,hp⟩
    obtain ⟨q,hq,rfl⟩ := matching l x y p hp
    rw [hg _ hq]
  · intro z
    rw [← hz (fun r i a => z ⟨i,r,a⟩)]
    unfold ml
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.prod_prod_type,prod_comm]
    rfl

def secantMap (d : ι → ℕ) (r : ℕ) (z : Fin r → ℂ) (v : Fin r → Factors d) : Tensor d :=
  fun a => ∑ t, z t * rankOne (v t) a

def Vanishes (r : ℕ) (p : Tensor d → ℂ) := ∀ z v, p (secantMap d r z v) = 0

/-- A nonzero product of disjoint projections gives an actual secant witness. -/
theorem partition_witness {r : ℕ} {L : List (Finset T)} (c : Cover univ L)
    (hf : Diag univ f) (hn : projections L f ≠ 0) (hr : L.length ≤ r) :
    ∃ z v, diagonal f (secantMap d r z v) ≠ 0 := by
  obtain ⟨l,hl,g,hg,ne⟩ := c.certificate hn
  let b : T → Fin r := fun j => ⟨l j,lt_of_lt_of_le (hl j (mem_univ _)) hr⟩
  by_contra! h
  apply ne
  apply pure_test b g
  · intro q hq
    exact hg q (fun _ _ h' => (h' (mem_univ _)).elim) fun i j => congrArg Fin.val (hq i j)
  · intro v
    exact ml_span hf (rankOne ∘ v) (fun z => h z v) b

theorem Plan.zero {p n r : ℕ} (plan : Plan d p n) (hp : Fintype.card T = p) (hr : n ≤ r)
    (hf : Diag univ f) (hz : Vanishes r (diagonal f)) : f = 0 := by
  by_contra hn
  obtain ⟨L,hL,hc,ne⟩ := plan.extract (card_univ.trans hp) hf hn
  obtain ⟨z,v,hv⟩ := partition_witness hL hf ne (hc.trans_le hr)
  exact hv (hz z v)

/-- The polarized m-th directional derivative, with the remaining arguments free. -/
def Killed (m : ℕ) (f : Form d T) :=
  ∀ S : Finset T, S.card = m → ∀ (v : Factors d) (w : T → Tensor d),
    ml f (fun j => if j ∈ S then rankOne v else w j) = 0

theorem killed_project {m : ℕ} (hz : Killed m f) (S : Finset T) (hs : S.card = m) :
    project S f = 0 := by
  let l (j : T) := if j ∈ S then none else some j
  have he : dot (project S f) f = 0 := by
    apply pure_test l
    · intro q hq
      apply project_sym
      intro i j hj
      specialize hq i j
      by_cases h : q i j ∈ S <;> simp [l,h,hj] at hq
      exact hq
    · intro v
      convert hz S hs (v none) (fun j => rankOne (v (some j))) using 2
      funext j
      by_cases h : j ∈ S <;> simp [l,h]
  by_contra hn
  have hp := energy_pos hn
  rw [← project_energy,pair,← project_selfAdjoint,he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem artinian {a : ℕ} (hf : Diag univ f) (hz : Killed (a+1) f)
    (hp : B d a < Fintype.card T) : f = 0 := by
  by_contra hn
  obtain ⟨S,_,hs,ne⟩ := cluster hf hn a (by rwa [card_univ])
  exact ne (killed_project hz S hs)

end SecantDegree
