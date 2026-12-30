import SecantCubic.CommonMixture

/-!
# Exchangeable purifications with discarded labels

The environment stores every discarded label. Keeping only a flag and
summing amplitudes of different discarded labels would add cross terms.
Permutation phases may depend on the environment.
-/
noncomputable section
namespace SecantCubic.QuantumDeFinetti
open Finset Equiv Matrix Filter Topology MeasureTheory
open scoped Classical ComplexOrder

structure Source (α : Type) (N : ℕ) where
  Ω : Type
  [finite : Fintype Ω]
  Env : Type
  tag : Ω → Env
  word : Ω → Fin N → Option α
  amp : Ω → ℂ
  unit : ∑ i, ‖amp i‖ ^ 2 = 1
  separates : ∀ i j, tag i = tag j → word i = word j → i = j
  symmetry : ∀ π : Perm (Fin N), ∃ e : Perm Ω,
    (∀ i, word (e i) = word i ∘ π) ∧
    (∀ i j, tag (e i) = tag (e j) ↔ tag i = tag j) ∧
    ∀ i j, tag i = tag j → amp (e i) * star (amp (e j)) = amp i * star (amp j)

attribute [instance] Source.finite

namespace Source
variable {α : Type} {N b : ℕ}

def keep (L : Finset α) : Option α → Option ↥L
  | none => none
  | some x => if h : x ∈ L then some ⟨x,h⟩ else none

def discard (L : Finset α) : Option α → Option α
  | none => none
  | some x => if x ∈ L then none else some x

theorem keep_some (L : Finset α) (a : Option α) (x : ↥L) :
    keep L a = some x ↔ a = some x.val := by
  cases a with
  | none => simp [keep]
  | some y =>
    by_cases hy : y ∈ L
    · simp [keep,hy,Subtype.ext_iff]
    · have hn : y ≠ x.val := by rintro rfl; exact hy x.property
      simp [keep,hy,hn]

theorem recover (L : Finset α) (a : Option α) :
    ((keep L a).map Subtype.val <|> discard L a) = a := by
  cases a with
  | none => rfl
  | some x => by_cases hx : x ∈ L <;> simp [keep,discard,hx]

theorem joint_injective (L : Finset α) {a d : Option α}
    (hk : keep L a = keep L d) (hd : discard L a = discard L d) : a = d := by
  exact (recover L a).symm.trans (by rw [hk,hd,recover])

variable (A : Source α N) (L : Finset α)

def visible (i : A.Ω) := keep L ∘ A.word i
def hidden (i : A.Ω) := (A.tag i,discard L ∘ A.word i)

theorem separate (i j : A.Ω) (hh : A.hidden L i = A.hidden L j)
    (hv : A.visible L i = A.visible L j) : i = j :=
  A.separates i j (congrArg Prod.fst hh) (funext fun a =>
    joint_injective L (congrFun hv a) (congrFun (congrArg Prod.snd hh) a))

def state : Matrix (Fin N → Option ↥L) (Fin N → Option ↥L) ℂ :=
  fun w v => ∑ i, ∑ j,
    if A.hidden L i = A.hidden L j ∧ A.visible L i = w ∧ A.visible L j = v
    then A.amp i * star (A.amp j) else 0

theorem positive : (A.state L).PosSemidef := by
  let Z := univ.image (A.hidden L)
  let x (e : A.Env × (Fin N → Option α)) (w : Fin N → Option ↥L) :=
    ∑ i, if A.hidden L i = e ∧ A.visible L i = w then A.amp i else 0
  have he : A.state L = ∑ e ∈ Z, rankOneMat (x e) := by
    ext w v
    simp only [state,Matrix.sum_apply,rankOneMat,x,map_sum,Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [sum_comm (s := Z)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := Z)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single_of_mem (A.hidden L i) (mem_image_of_mem _ (mem_univ i))]
    · by_cases hh : A.hidden L i = A.hidden L j
      · by_cases hv : A.visible L i = w <;> by_cases hw : A.visible L j = v <;>
          simp [hh,hv,hw]
      · simp [hh,Ne.symm hh]
    · intro e _ hn
      simp [Ne.symm hn]
  rw [he]
  induction Z using Finset.induction_on with
  | empty => rw [sum_empty]; exact PosSemidef.zero
  | @insert e s hn ih =>
    rw [sum_insert hn]
    exact (rankOneMat_posSemidef (x e)).add ih

theorem trace_one : (A.state L).trace = 1 := by
  simp only [Matrix.trace,Matrix.diag,state]
  rw [sum_comm,← Complex.ofReal_one,← A.unit,Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single i]
  · simp [Complex.sq_norm,Complex.normSq_eq_conj_mul_self,mul_comm]
  · intro j _ hne
    refine sum_eq_zero fun w _ => ite_eq_right ?_
    exact fun ⟨hh,hi,hj⟩ => hne (A.separate L i j hh (hi.trans hj.symm)).symm
  · simp

theorem symmetric (π : Perm (Fin N)) (w v : Fin N → Option ↥L) :
    A.state L (w ∘ π) (v ∘ π) = A.state L w v := by
  obtain ⟨e,hw,hh,ha⟩ := A.symmetry π
  have he {β : Type} (f g : Fin N → β) : f ∘ π = g ∘ π ↔ f = g :=
    ⟨fun h => funext fun i => by simpa using congrFun h (π.symm i),fun h => h ▸ rfl⟩
  symm
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp only [hidden,visible,hw,Prod.mk.injEq,hh,← Function.comp_assoc,he]
  split
  · next h => exact (ha i j h.1.1).symm
  · rfl

def front {β : Type} (hb : b ≤ N) (x : Fin N → β) (r : Fin b) := x (r.castLE hb)

def back {β : Type} (hb : b ≤ N) (x : Fin N → β) (r : Fin (N - b)) :=
  x ⟨r.val + b, by omega⟩

theorem split_word {β : Type} (hb : b ≤ N) (x : Fin N → β)
    (w : Fin b → β) (u : Fin (N - b) → β) :
    x = concatWord hb w u ↔ front hb x = w ∧ back hb x = u := by
  constructor
  · rintro rfl
    constructor
    · funext i
      simp [front,concatWord,i.isLt]
    · funext i
      simp [back,concatWord]
  · rintro ⟨rfl,rfl⟩
    funext r
    unfold concatWord
    split
    · rfl
    · unfold back
      congr 1
      ext
      simp only
      omega

def matchPair (hb : b ≤ N) (w v : Fin b → α) (i j : A.Ω) : Prop :=
  A.tag i = A.tag j ∧ back hb (A.word i) = back hb (A.word j) ∧
    front hb (A.word i) = some ∘ w ∧ front hb (A.word j) = some ∘ v

def coefficient (hb : b ≤ N) (w v : Fin b → α) : ℂ :=
  ∑ i, ∑ j, if A.matchPair hb w v i j then A.amp i * star (A.amp j) else 0

theorem retained (hb : b ≤ N) (w v : Fin b → ↥L) (i j : A.Ω) :
    (A.hidden L i = A.hidden L j ∧
      front hb (A.visible L i) = some ∘ w ∧ front hb (A.visible L j) = some ∘ v ∧
      back hb (A.visible L i) = back hb (A.visible L j)) ↔
    A.matchPair hb (Subtype.val ∘ w) (Subtype.val ∘ v) i j := by
  have head (k : A.Ω) (a : Fin b → ↥L) :
      front hb (A.visible L k) = some ∘ a ↔
      front hb (A.word k) = some ∘ (Subtype.val ∘ a) := by
    simp only [funext_iff,front,visible,Function.comp_apply,keep_some]
  rw [head,head,hidden,hidden,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ht,hd⟩,hi,hj,hv⟩
    exact ⟨ht,funext fun r => joint_injective L (congrFun hv r)
      (congrFun hd ⟨r.val + b, by omega⟩),hi,hj⟩
  · rintro ⟨ht,hb',hi,hj⟩
    refine ⟨⟨ht,?_⟩,hi,hj,funext fun r => congrArg (keep L) (congrFun hb' r)⟩
    have mi := (split_word hb (A.word i) _ _).mpr ⟨hi,rfl⟩
    have mj := (split_word hb (A.word j) _ _).mpr ⟨hj,rfl⟩
    rw [mi,mj,hb']
    funext r
    simp only [Function.comp_apply,concatWord]
    split
    · simp [discard]
    · rfl

theorem reduced (hb : b ≤ N) (w v : Fin b → ↥L) :
    partialTrace hb (A.state L) (some ∘ w) (some ∘ v) =
    A.coefficient hb (Subtype.val ∘ w) (Subtype.val ∘ v) := by
  simp only [partialTrace,state,coefficient,split_word]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (back hb (A.visible L j)),← A.retained L hb w v]
  · split_ifs <;> first | rfl | tauto
  · intro u _ hn
    simp [Ne.symm hn]
  · simp

theorem diagonal (hb : b ≤ N) (w : Fin b → α) :
    (A.coefficient hb w w).re =
      ∑ i, if front hb (A.word i) = some ∘ w then ‖A.amp i‖ ^ 2 else 0 := by
  simp only [coefficient,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp [matchPair,apply_ite Complex.re,Complex.mul_conj,Complex.sq_norm]
  · intro j _ hn
    have h : ¬ A.matchPair hb w w i j := by
      rintro ⟨ht,htail,hi,hj⟩
      exact hn (A.separates j i ht.symm (((split_word hb _ _ _).mpr ⟨hj,htail.symm⟩).trans
        ((split_word hb _ _ _).mpr ⟨hi,rfl⟩).symm))
    simp [h]
  · simp

variable {M : ℕ → ℕ} (D : ∀ j, Source α (M j)) {F : ℕ → Finset α}

def nested (hF : Monotone F) : Nested F M where
  mono := hF
  state L j := (D j).state (F L)
  psd L j := (D j).positive (F L)
  unit L j := (D j).trace_one (F L)
  symmetric L j := (D j).symmetric (F L)
  consistent := by
    intro L L' h j b hb w v
    exact ((D j).reduced (F L') hb (fun r => ⟨(w r).1,hF h (w r).2⟩)
      (fun r => ⟨(v r).1,hF h (v r).2⟩)).trans ((D j).reduced (F L) hb w v).symm

theorem mixture [Countable α] [DecidableEq α] (hF : Monotone F)
    (hp : Tendsto M atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (SubStateSpace α)), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      (nested D hF).Represents φ μ :=
  (nested D hF).common hp

/-- The same subsequence gives limits for *untruncated* words. -/
theorem raw_limits [Countable α] [DecidableEq α] (hF : Monotone F)
    (hex : ∀ a : α, ∀ᶠ L in atTop, a ∈ F L) (hp : Tendsto M atTop atTop) :
    ∃ (φ : ℕ → ℕ) (μ : Measure (SubStateSpace α)), StrictMono φ ∧ IsProbabilityMeasure μ ∧
      (nested D hF).Represents φ μ ∧
      ∀ b (w v : Fin b → α), Tendsto
        (fun j => if hb : b ≤ M (φ j) then (D (φ j)).coefficient hb w v else 0)
        atTop (𝓝 (∫ x : SubStateSpace α, ∏ r, x.val (w r,v r) ∂μ)) := by
  obtain ⟨φ,μ,hφ,hμ,H⟩ := mixture D hF hp
  refine ⟨φ,μ,hφ,hμ,H,?_⟩
  intro b w v
  obtain ⟨L,hw,hv⟩ := ((eventually_all.mpr fun i => hex (w i)).and
    (eventually_all.mpr fun i => hex (v i))).exists
  refine (H L b (fun i => ⟨w i,hw i⟩) (fun i => ⟨v i,hv i⟩)).congr' ?_
  filter_upwards [(hp.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop b)] with j hj
  change b ≤ M (φ j) at hj
  rw [Nested.entry,dite_eq_left hj,dite_eq_left hj]
  exact (D (φ j)).reduced (F L) hj (fun i => ⟨w i,hw i⟩) (fun i => ⟨v i,hv i⟩)

end Source
end SecantCubic.QuantumDeFinetti
