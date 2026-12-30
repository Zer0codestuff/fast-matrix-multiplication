module
public import StrongListColoring.Grid
public import StrongListColoring.Orientation
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Rat

/-! From modular graph coefficients to list coloring and Alon-Tarsi witnesses. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open Finset MvPolynomial
open scoped Classical Pointwise

variable {V W E : Type*}

def ends (e : Sym2 V) : V × V := e.out

theorem ends_eq (e : Sym2 V) : s((ends e).1, (ends e).2) = e := Sym2.mk_fst_out_snd_out e

theorem graphPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset E) (D : E → V × V) :
    MvPolynomial.map f (graphPoly R s D) = graphPoly S s D := by
  simp [graphPoly]

/-- Pull a nonzero bounded coefficient through divisibility and vertex padding. -/
theorem descendCoefficient {R : Type*} [CommRing R] (i : V ↪ W) (f : MvPolynomial V R)
    (g : MvPolynomial W R) (hdiv : rename i f ∣ g) (d : W →₀ ℕ) (hd : g.coeff d ≠ 0) :
    ∃ t : V →₀ ℕ, f.coeff t ≠ 0 ∧ ∀ v, t v ≤ d (i v) := by
  obtain ⟨q, rfl⟩ := hdiv
  obtain ⟨a, ha, b, _, rfl⟩ := mem_add.mp (support_mul _ _ (mem_support_iff.mpr hd))
  rw [support_rename_of_injective i.injective] at ha
  obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
  refine ⟨t, mem_support_iff.mp ht, fun v => ?_⟩
  simp [Finsupp.mapDomain_apply_of_injective i.injective]

variable [Fintype V]

def P (R : Type*) [CommRing R] (G : SimpleGraph V) := graphPoly R G.edgeFinset ends

def ATBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Sym2 V → V × V, (∀ e ∈ G.edgeFinset, s((D e).1, (D e).2) = e) ∧
    (∀ v, outDeg G.edgeFinset D v < k) ∧ EE G.edgeFinset D ≠ EO G.edgeFinset D

def Choosable (C : Type*) (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) →
    ∃ c : V → C, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v

theorem atBound_of_coeff {G : SimpleGraph V} {d : V →₀ ℕ} {k : ℕ}
    (h : (P ℤ G).coeff d ≠ 0) (hk : ∀ v, d v < k) : ATBound G k := by
  obtain ⟨t, _, heq, hdiff⟩ := alonTarsiOrientation G.edgeFinset ends d h
  refine ⟨reverseAt ends t, ?_, heq.symm ▸ hk, hdiff⟩
  intro e _
  unfold reverseAt
  split
  · exact (Sym2.eq_swap).trans (ends_eq e)
  · exact ends_eq e

theorem listColoring_of_coeff (C : Type*) {G : SimpleGraph V} {d : V →₀ ℕ} {k : ℕ}
    (h : (P ℤ G).coeff d ≠ 0) (hk : ∀ v, d v < k) : Choosable C G k := by
  intro L hL
  let U := univ.biUnion L
  let f (c : C) : ℚ := if h : c ∈ U then ((Fintype.equivFin ↥U ⟨c, h⟩).val : ℚ) else 0
  have hf (v : V) : Set.InjOn f (↑(L v)) := by
    intro a ha b hb hab
    have hu : a ∈ U := mem_biUnion.mpr ⟨v, mem_univ _, ha⟩
    have hv : b ∈ U := mem_biUnion.mpr ⟨v, mem_univ _, hb⟩
    simp only [f, dite_eq_left hu, dite_eq_left hv, Nat.cast_inj] at hab
    exact congrArg Subtype.val ((Fintype.equivFin ↥U).injective (Fin.ext hab))
  have hc : (P ℚ G).coeff d ≠ 0 := by
    unfold P
    rw [← graphPoly_map (Int.castRingHom ℚ), coeff_map]
    exact Int.cast_ne_zero.mpr h
  have hh := graphPoly_homogeneous ℚ G.edgeFinset (@ends V)
  have he : d.degree = G.edgeFinset.card := by
    by_contra hn
    exact hc (hh.coeff_eq_zero hn)
  have hdeg : (P ℚ G).totalDegree ≤ d.degree := by
    rw [he]
    exact (hh.totalDegree (ne_zero_iff.mpr ⟨d, hc⟩)).le
  obtain ⟨x, hx, hn⟩ := combinatorialNullstellensatz (P ℚ G) d hc hdeg
    (fun v => (L v).image f) (fun v => by
      rw [card_image_of_injOn (hf v)]
      exact (hk v).trans_le (hL v))
  choose c hm hcx using fun v => mem_image.mp (hx v)
  refine ⟨c, hm, fun u v huv heq => ?_⟩
  have he' : x u = x v := by rw [← hcx, ← hcx, heq]
  apply hn
  rw [P, graphPoly, map_prod]
  refine prod_eq_zero (SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr huv)) ?_
  rw [map_sub, eval_X, eval_X, sub_eq_zero]
  rcases Sym2.eq_iff.mp (ends_eq s(u, v)) with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rwa [ha, hb]
  · rwa [ha, hb, eq_comm]

theorem consequences (C : Type*) {G : SimpleGraph V} {d : V →₀ ℕ} {k p : ℕ}
    (h : (P (ZMod p) G).coeff d ≠ 0) (hk : ∀ v, d v < k) :
    (P ℤ G).coeff d ≠ 0 ∧ ATBound G k ∧ Choosable C G k := by
  have hz : (P ℤ G).coeff d ≠ 0 := by
    unfold P at *
    rw [← graphPoly_map (Int.castRingHom (ZMod p)), coeff_map] at h
    exact fun h0 => h (by rw [h0, map_zero])
  exact ⟨hz, atBound_of_coeff hz hk, listColoring_of_coeff C hz hk⟩

end StrongListColoring
