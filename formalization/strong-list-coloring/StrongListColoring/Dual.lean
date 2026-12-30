module
public import StrongListColoring.Span
public import StrongListColoring.Main

/-! Extracting an individual loopless dual multigraph by successive adjoint lifts. -/
@[expose] public section
noncomputable section
namespace StrongListColoring
open MvPolynomial Finset
open scoped Classical
variable {V K E : Type*} [Field K] [Fintype V] {p : ℕ} [Fact p.Prime]

def multidegree : List (V × V) → V → ℕ
  | [] => 0
  | (u,v) :: L => raise u v (multidegree L)

def multiPoly (K : Type*) [Field K] (L : List (V × V)) :=
  (L.map (fun e => D K e.1 e.2)).prod

omit [Fintype V] in
theorem BracketProduct.realize {d : V → ℕ} {f : MvPolynomial V K} (h : BracketProduct d f) :
    ∃ L : List (V × V), (∀ e ∈ L, e.1 ≠ e.2) ∧ multidegree L = d ∧ multiPoly K L = f := by
  induction h with
  | empty => exact ⟨[], by simp, rfl, rfl⟩
  | @edge d f i j hij _ ih =>
    obtain ⟨L,hL,rfl,rfl⟩ := ih
    exact ⟨(i,j)::L, by intro e he; rcases List.mem_cons.mp he with rfl | hh; exact hij; exact hL _ hh,rfl,rfl⟩

theorem GraphSpan.select {d : V → ℕ} {f : MvPolynomial V K} (hf : GraphSpan d f)
    (e : V → ℕ) (g h : MvPolynomial V K) (hn : contract e g (h*f) ≠ 0) :
    ∃ r, BracketProduct d r ∧ contract e g (h*r) ≠ 0 := by
  induction hf generalizing h with
  | zero => simp [contract_zero] at hn
  | one => exact ⟨1, .empty, hn⟩
  | @edge d f i j hij _ ih =>
    rw [← mul_assoc] at hn
    obtain ⟨r, hr, hne⟩ := ih _ hn
    exact ⟨_, .edge hij hr, by rw [← mul_assoc]; exact hne⟩
  | @sub d f q _ _ a b =>
    by_cases h₁ : contract e g (h*f) = 0
    · apply b h
      intro h₂
      rw [mul_sub, contract_sub, h₁, h₂, sub_self] at hn
      contradiction
    exact a h h₁
  | scale c _ ih =>
    rw [mul_left_comm h, contract_scale] at hn
    exact ih h (right_ne_zero_of_mul hn)

theorem contract_one : contract (0 : V → ℕ) (1 : MvPolynomial V K) 1 = 1 := by
  change contract (0 : V → ℕ) (monomial 0 (1 : K)) (monomial 0 1) = 1
  rw [contract_mono]
  simp [kernel,raw]

theorem norm_ne_zero {d : V → ℕ} (h : ∀ i, d i < p) : normFactor (ZMod p) d ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => factorial_ne_zero _ (h i)

/-- Each step lifts a dual element inside the span and preserves the exact contraction. -/
theorem dualLift {u v : V} (huv : u ≠ v) {d : V → ℕ} (hp : d u + d v + 2 < p)
    {f g : MvPolynomial V (ZMod p)} (hf : Bounded d f) (hg : GraphSpan d g) :
    ∃ q, GraphSpan (raise u v d) q ∧
      contract (raise u v d) (M u v f) q = contract d f g := by
  obtain ⟨B,hB,hInv⟩ := polynomialInverse huv d hp
  refine ⟨_, GraphSpan.edge huv (hg.polynomial huv hB), ?_⟩
  rw [contract_M huv hf]
  change contract d f (T u v (d u) (d v) (B g)) = _
  rw [(hInv g hg.bounded).2]

theorem spanDual (s : Finset E) (F : E → V × V)
    (hloop : ∀ e ∈ s, (F e).1 ≠ (F e).2)
    (hore : ∀ e ∈ s, degrees s F (F e).1 + degrees s F (F e).2 < p) :
    ∃ q, GraphSpan (degrees s F) q ∧ contract (degrees s F) (graphPoly (ZMod p) s F) q = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    have h : degrees ∅ F = 0 := by ext; simp [degrees, outDeg, inDeg, counts]
    rw [h, graphPoly, prod_empty]
    exact ⟨1, .one, contract_one⟩
  | @insert e s he ih =>
    have hne := hloop e (mem_insert_self ..)
    rw [degrees_insert s F he] at hore ⊢
    have hl := fun i (h : i ∈ s) => hloop i (mem_insert_of_mem h)
    have ho : ∀ i ∈ s, degrees s F (F i).1 + degrees s F (F i).2 < p := by
      intro i h
      have hle := hore i (mem_insert_of_mem h)
      simp only [raise,bump] at hle
      omega
    obtain ⟨q,hq,hc⟩ := ih hl ho
    have hp : degrees s F (F e).1 + degrees s F (F e).2 + 2 < p := by
      have hh := hore e (mem_insert_self ..)
      simp [raise,bump,hne,hne.symm] at hh
      omega
    obtain ⟨r,hr,hcr⟩ := dualLift hne hp (graphProduct_survives s F hl ho).1 hq
    refine ⟨r, hr, ?_⟩
    rw [graphPoly, prod_insert he]
    exact hcr.trans hc

theorem graph_degrees (G : SimpleGraph V) : degrees G.edgeFinset ends = fun v => G.degree v := by
  funext v
  exact degrees_mapped G (Function.Embedding.refl V) v

/-- Equation (8) with the normalized tensor product of the binary pairings. -/
theorem normalizedDual (G : SimpleGraph V) (h : Ore G p) :
    ∃ q, GraphSpan (fun v => G.degree v) q ∧ pairing (fun v => G.degree v) (P (ZMod p) G) q = 1 := by
  have hp := (Fact.out : p.Prime)
  have hl := fun e (he : e ∈ G.edgeFinset) => (edge_adj G he).ne
  have ho : ∀ e ∈ G.edgeFinset, degrees G.edgeFinset ends (ends e).1 +
      degrees G.edgeFinset ends (ends e).2 < p := by
    rw [graph_degrees]
    exact fun _ he => h _ _ (edge_adj G he)
  obtain ⟨q,hq,hc⟩ := spanDual G.edgeFinset ends hl ho
  rw [graph_degrees] at hq hc
  have hn := norm_ne_zero (p := p) (d := fun v => G.degree v) (by
    intro i; have := h.degree i; have := hp.two_le; omega)
  refine ⟨_, GraphSpan.scale (normFactor (ZMod p) (fun v => G.degree v)) hq, ?_⟩
  rw [pairing, P, contract_scale, hc, mul_one, div_self hn]

/-- Equation (9). The list indexes individual edges, so parallel copies are allowed. -/
theorem dualMultigraph (G : SimpleGraph V) (h : Ore G p) :
    ∃ L : List (V × V), (∀ e ∈ L, e.1 ≠ e.2) ∧ (∀ v, multidegree L v = G.degree v) ∧
      pairing (fun v => G.degree v) (P (ZMod p) G) (multiPoly (ZMod p) L) ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨q,hq,hc⟩ := normalizedDual G h
  have hn : contract (fun v => G.degree v) (P (ZMod p) G) (1*q) ≠ 0 := by
    rw [one_mul]
    intro hz
    rw [pairing,hz,zero_div] at hc
    exact zero_ne_one hc
  obtain ⟨r,hr,hcr⟩ := hq.select _ _ _ hn
  obtain ⟨L,hL,hd,rfl⟩ := hr.realize
  rw [one_mul] at hcr
  exact ⟨L,hL,fun v => congrFun hd v, div_ne_zero hcr (norm_ne_zero (by
    intro i; have := h.degree i; have := hp.two_le; omega))⟩

end StrongListColoring
