import SecantCubic.SlotMoments

/-!
# Local tests from the purification and one-slot probabilities
-/
noncomputable section
namespace SecantCubic.Cut.Slot
open Matrix Finset Sum Filter Topology QuantumDeFinetti QuantumDeFinetti.Source
open scoped Classical

variable {κ : CubicFormat} {N b : ℕ} {α : Type}

theorem unique_tail (A : Source α N) (hb : b ≤ N) (w v : Fin b → α) {i j k : A.Ω}
    (h : A.matchPair hb w v i j) (g : A.matchPair hb w v i k) : j = k := by
  apply A.separates _ _ (h.1.symm.trans g.1)
  exact ((split_word hb _ _ _).mpr ⟨h.2.2.2,h.2.1.symm⟩).trans
    ((split_word hb _ _ _).mpr ⟨g.2.2.2,g.2.1.symm⟩).symm

theorem same_amplitude (A : Source α N) (hb : b ≤ N) (w v : Fin b → α)
    (h : ∀ i, Source.front hb (A.word i) = some ∘ w →
      ∃ j, A.matchPair hb w v i j ∧ A.amp j = A.amp i) :
    A.coefficient hb w v = A.coefficient hb w w := by
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : Source.front hb (A.word i) = some ∘ w
  · obtain ⟨j,hj,ha⟩ := h i hi
    have hii : A.matchPair hb w w i i := ⟨rfl,rfl,hi,hi⟩
    rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hn => ite_eq_right
      (fun hk => hn (unique_tail A hb w v hk hj))),ite_eq_left hj]
    symm
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hn => ite_eq_right
      (fun hk => hn (unique_tail A hb w w hk hii))),ite_eq_left hii,ha]
  · simp [matchPair,hi]

structure Sectors (A : Source (Symbol κ) N) : Prop where
  even : ∀ (hb : 2 ≤ N) (a b : Symbol κ), pairs a → pairs b →
    ∀ i, Source.front hb (A.word i) = some ∘ ![a,b] →
      ∃ j, A.matchPair hb ![a,b] ![b,a] i j ∧ A.amp j = A.amp i
  tagged : ∀ i j, A.tag i = A.tag j → ∀ t (a b : CubicLetter κ),
    A.word i t = some (inl a) → A.word j t = some (inl b) → a.1 = b.1

variable {M : ℕ → ℕ} {D : ∀ j, Source (Symbol κ) (M j)}

theorem Sectors.banks (hs : ∀ᶠ j in atTop, Sectors (D j)) (i k : CubicLetter κ)
    (hik : i.1 ≠ k.1) :
    Tendsto (fun n => sample D n ![inl i,inl k] ![inl k,inl i]) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with j hj
  unfold sample
  split
  · next hb =>
    symm
    refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ite_eq_right ?_
    rintro ⟨he,_,hi,hk⟩
    exact hik (hj.tagged u v he ((0 : Fin 2).castLE hb) i k (congrFun hi 0) (congrFun hk 0))
  · rfl

theorem Sectors.tests {a : CubicLetter κ → ℝ} (hs : ∀ᶠ j in atTop, Sectors (D j))
    (hr : ∀ i k, Probe.Small (rowTest a i k) D) : Tests D a where
  swap := by
    intro i k hi hk
    apply tendsto_const_nhds.congr'
    filter_upwards [hs] with j hj
    unfold sample
    split
    · next hb => rw [same_amplitude _ hb _ _ (hj.even hb i k hi hk),sub_self]
    · simp
  banks := Sectors.banks hs
  rows := hr

def mark : Option α → Option α → ℝ
  | none, _ => 1
  | some a, x => if x = some a then 1 else 0

def diagCoord (a : Option α) : Source.Coord α := a.map (fun i => (i,i))

theorem mark_first (A : Source α N) (h : 1 ≤ N) (a : α) :
    (A.coefficient h ![a] ![a]).re =
      ∑ i, ‖A.amp i‖^2 * mark (some a) (A.word i ⟨0, by omega⟩) := by
  rw [A.diagonal]
  refine sum_congr rfl fun i _ => ?_
  simp [funext_iff,Source.front,mark]
  rfl

theorem mark_second (A : Source α N) (h : 2 ≤ N) (a : α) :
    (A.coefficient (show 1 ≤ N by omega) ![a] ![a]).re =
      ∑ i, ‖A.amp i‖^2 * mark (some a) (A.word i ⟨1, by omega⟩) := by
  let s : Fin N := ⟨0,by omega⟩
  let t : Fin N := ⟨1,by omega⟩
  obtain ⟨e,hw,_,ha⟩ := A.symmetry (Equiv.swap t s)
  rw [mark_first]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have he : ‖A.amp (e i)‖^2 = ‖A.amp i‖^2 := by
    simpa [Complex.mul_conj,Complex.sq_norm] using congrArg Complex.re (ha i i rfl)
  change _ = _ * mark _ (A.word (e i) t)
  rw [he,hw,Function.comp_apply,Equiv.swap_apply_left]

theorem joint_diagonal (A : ∀ j, Source α (M j)) (j : ℕ) (h : 2 ≤ M j) (a b : Option α) :
    (joint A j (diagCoord a) (diagCoord b)).re = ∑ i, ‖(A j).amp i‖^2 *
      (mark a ((A j).word i ⟨0,by omega⟩) * mark b ((A j).word i ⟨1,by omega⟩)) := by
  cases a <;> cases b
  · simpa [diagCoord,joint,mark] using (A j).unit.symm
  · rename_i b
    simpa [diagCoord,joint,sample,h,show 1 ≤ M j by omega,mark] using mark_second (A j) h b
  · rename_i a
    simpa [diagCoord,joint,sample,h,show 1 ≤ M j by omega,mark] using
      mark_first (A j) (by omega) a
  · simp only [diagCoord,Option.map_some,joint,sample,dite_eq_left h,Source.diagonal]
    refine sum_congr rfl fun i _ => ?_
    simp [funext_iff,Fin.forall_fin_two,Source.front,mark,ite_and,mul_ite]
    split_ifs <;> first | rfl | solve_by_elim

variable {I : Type} [Fintype I]

def response (d : I → Option α) (c : I → ℝ) (a : Option α) := ∑ i, c i * mark (d i) a

theorem noise_diagonal (A : ∀ j, Source α (M j)) (j : ℕ) (h : 2 ≤ M j)
    (P : Probe α I) (d : I → Option α) (c : I → ℝ)
    (hd : ∀ i, P.coord i = diagCoord (d i)) (hc : ∀ i, P.weight i = c i) :
    P.noise A j = ∑ i, ‖(A j).amp i‖^2 *
      (response d c ((A j).word i ⟨0,by omega⟩) * response d c ((A j).word i ⟨1,by omega⟩)) := by
  simp only [Probe.noise,Complex.re_sum,hd,hc,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,joint_diagonal A j h,response]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring

abbrev LabelsAt (κ : CubicFormat) (L : ℕ) :=
  Index κ L ⊕ (Index κ L × Index κ L × Index κ L)

variable {L : ℕ}

def label : LabelsAt κ L → Symbol κ
  | inl a => inl a.val
  | inr (e,i,k) => inr (e.val,i.val,k.val)

theorem label_injective : Function.Injective (label : LabelsAt κ L → Symbol κ) := by
  rintro (i|⟨e,i,k⟩) (a|⟨d,j,l⟩) <;> simp [label]

def valid : LabelsAt κ L → Prop
  | inl _ => True
  | inr (e,i,k) => ColorTriple κ e.val.1 i.val.1 k.val.1 ∧ code i.val < code k.val

def Retained (L : ℕ) (s : Option (Symbol κ)) : Prop :=
  ∃ a : LabelsAt κ L, valid a ∧ s = some (label a)

def symbolAt : Option (LabelsAt κ L) → Option (Symbol κ)
  | none => none
  | some (inl i) => some (inl i.val)
  | some (inr (e,i,k)) => some (addr e.val i.val k.val)

def weightAt : Option (LabelsAt κ L) → ℝ
  | none => -1
  | some (inl _) => 1
  | some (inr (e,i,k)) => if valid (inr (e,i,k)) ∨ valid (inr (e,k,i)) then 1 / 2 else 0

theorem mass_weight (i : Option (LabelsAt κ L)) :
    (massTest κ L).weight i = weightAt i := by
  rcases i with _|i|⟨e,i,k⟩
  · simp [massTest,weightAt]
  · simp [massTest,weightAt]
  have hh : ColorTriple κ e.val.1 k.val.1 i.val.1 ↔ ColorTriple κ e.val.1 i.val.1 k.val.1 := by
    unfold ColorTriple
    simp only [add_comm (if _ = k.val.1 then (1 : ℕ) else 0) (if _ = i.val.1 then 1 else 0)]
  simp only [massTest,weightAt,valid,hh,orient]
  split_ifs <;> simp_all
  omega

theorem mass_response (s : Option (Symbol κ)) (L : ℕ) :
    response (symbolAt (L := L)) weightAt s = if Retained L s then 0 else -1 := by
  let F (a : LabelsAt κ L) := if valid a then mark (some (label a)) s else 0
  have hf (e i k : Index κ L) :
      weightAt (some (inr (e,i,k))) * mark (symbolAt (some (inr (e,i,k)))) s =
        (F (inr (e,i,k)) + F (inr (e,k,i))) / 2 := by
    simp only [weightAt,symbolAt,F,label,addr]
    by_cases hi : valid (inr (e,i,k))
    · have hl : code i.val < code k.val := hi.2
      have hn : ¬ valid (inr (e,k,i)) := fun h => hl.not_gt h.2
      simp [hi,hn,hl]; ring
    by_cases hk : valid (inr (e,k,i))
    · have hl : code k.val < code i.val := hk.2
      simp [hi,hk,hl.not_gt]; ring
    simp [hi,hk]
  have he (e : Index κ L) : ∑ i, ∑ k, (F (inr (e,i,k)) + F (inr (e,k,i))) / 2 =
      ∑ i, ∑ k, F (inr (e,i,k)) := by
    simp only [← sum_div,sum_add_distrib]
    rw [sum_comm (f := fun i k => F (inr (e,k,i)))]
    ring
  have hu : response (symbolAt (L := L)) weightAt s = -1 + ∑ a, F a := by
    rw [response,Fintype.sum_option]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,hf,he]
    have hs (i : Index κ L) : F (inl i) = mark (some (inl i.val)) s := by
      unfold F
      rw [ite_eq_left (show valid (inl i) from trivial)]
      rfl
    simp only [hs,weightAt,symbolAt,mark,mul_one,one_mul]
  rw [hu]
  split
  · next hs =>
    obtain ⟨a,ha,rfl⟩ := hs
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [F,ha,mark]
    · intro b _ hn
      have hne : label a ≠ label b := fun h => hn (label_injective h).symm
      simp [F,mark,hne]
  · next hs =>
    rw [sum_eq_zero]
    · simp
    · intro a _
      by_cases ha : valid a
      · have hn : s ≠ some (label a) := fun h => hs ⟨a,ha,h⟩
        simp [F,ha,mark,hn]
      · simp [F,ha]

def erased (A : Source (Symbol κ) N) (L : ℕ) (h : 1 ≤ N) : ℝ :=
  ∑ i, if Retained L (A.word i ⟨0,by omega⟩) then 0 else ‖A.amp i‖^2

theorem mass_noise_le (D : ∀ j, Source (Symbol κ) (M j)) (L j : ℕ) (hj : 2 ≤ M j) :
    (massTest κ L).noise D j ≤ erased (D j) L (by omega) := by
  have hcoord (i : Option (LabelsAt κ L)) : (massTest κ L).coord i = diagCoord (symbolAt i) := by
    rcases i with _|i|⟨e,i,k⟩ <;> rfl
  rw [noise_diagonal D j hj _ symbolAt weightAt hcoord mass_weight]
  refine sum_le_sum fun i _ => ?_
  rw [mass_response,mass_response]
  split_ifs <;> simp

def Tight (D : ∀ j, Source (Symbol κ) (M j)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ᶠ j in atTop, ∀ hj : 1 ≤ M j, erased (D j) L hj ≤ ε

theorem Tight.mass (h : Tight D) (hp : Tendsto M atTop atTop) : Probe.Small (massTest κ) D := by
  intro ε hε
  filter_upwards [h ε hε] with L hL
  filter_upwards [hL,hp.eventually (eventually_ge_atTop 2)] with j hj hk
  exact (mass_noise_le D L j hk).trans (hj _)

end SecantCubic.Cut.Slot
