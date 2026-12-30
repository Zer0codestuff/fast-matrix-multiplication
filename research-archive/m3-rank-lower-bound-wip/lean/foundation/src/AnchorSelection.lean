import StationaryAnchors
import RankOneRelations
/-! Select one normalized stationary word from each active two-coordinate
class, and count its disjoint support. This is the exact finite-dimensional
replacement for an abstract maximal-invariant quotient. -/
open scoped BigOperators
namespace M3Pointcap
open M3Foundation
variable {K I X : Type*} [Field K] [Fintype I] [AddCommGroup X] [Module K X]

noncomputable def wordSupport (x : I→K) : Finset I := by classical exact Finset.univ.filter (fun j => x j≠0)
noncomputable def equalityClass (p : I→X→ₗ[K] K) (i : I) : Finset I := by
  classical exact Finset.univ.filter (fun j => p j=p i)

theorem mem_wordSupport (x : I→K) (i : I) : i∈wordSupport x↔x i≠0 := by classical simp [wordSupport]
theorem mem_equalityClass (p : I→X→ₗ[K] K) (i j : I) : j∈equalityClass p i↔p j=p i := by classical simp [equalityClass]

theorem mask_support_le (p : I→X→ₗ[K] K) (i : I) (x : I→K)
    (h : classMask p i x=x) : wordSupport x⊆equalityClass p i := by
  classical
  intro j hj
  have hn := (mem_wordSupport x j).mp hj
  rw [mem_equalityClass]
  by_contra he
  apply hn
  rw [← h]
  simp [classMask,he]

theorem stationary_full_class (p : I→X→ₗ[K] K) (D : Submodule K (I→K))
    (hc : ∀ i,(equalityClass p i).card≤2)
    (hword : ∀ i x,x∈D→x≠0→classMask p i x=x→(wordSupport x).card=2)
    (i : I) (x : I→K) (hx : x∈D) (hxn : x≠0) (hm : classMask p i x=x) :
    wordSupport x=equalityClass p i := by
  apply Finset.eq_of_subset_of_card_le (mask_support_le p i x hm)
  rw [hword i x hx hxn hm]
  exact hc i

theorem choose_stationary_anchors (p : I→X→ₗ[K] K) (D : Submodule K (I→K))
    (Z : Finset I) (hc : ∀ i,(equalityClass p i).card≤2)
    (hword : ∀ i x,x∈D→x≠0→classMask p i x=x→
      (wordSupport x).card=2 ∧ wordSupport x⊆Z) :
    ∃ n : ℕ,∃ s : Fin n→I,∃ w : Fin n→I→K,
      2*n≤Z.card ∧ (∀ a,w a∈D) ∧
      (∀ a b,w a (s b)=if a=b then 1 else 0) ∧
      (∀ a j,w a j≠0→p j=p (s a)) ∧
      (∀ i x,x∈D→classMask p i x=x→x∈(anchorProjection s w).range) := by
  classical
  let Act := Finset.univ.filter (fun j : I => ∃ x∈D,classMask p j x=x ∧ x j≠0)
  let C := Act.image p
  let A := ↥C
  have hchoose (a : A) : ∃ j∈Act,p j=a.val := Finset.mem_image.mp a.property
  choose s hs hsp using hchoose
  have hws (a : A) : ∃ x∈D,classMask p (s a) x=x ∧ x (s a)≠0 :=
    (Finset.mem_filter.mp (hs a)).2
  choose v hv hvm hvn using hws
  let w : A→I→K := fun a => (v a (s a))⁻¹ • v a
  have hw (a : A) : w a∈D := D.smul_mem _ (hv a)
  have hwm (a : A) : classMask p (s a) (w a)=w a := by
    change classProj p (s a) ((v a (s a))⁻¹ • v a)=w a
    rw [map_smul,show classProj p (s a) (v a)=v a from hvm a]
  have hwa (a : A) : w a (s a)=1 := inv_mul_cancel₀ (hvn a)
  have hwn (a : A) : w a≠0 := by intro he; exact one_ne_zero ((hwa a).symm.trans (congrFun he (s a)))
  have hfull (a : A) : wordSupport (w a)=equalityClass p (s a) :=
    stationary_full_class p D hc (fun i x hx hxn hm => (hword i x hx hxn hm).1)
      (s a) (w a) (hw a) (hwn a) (hwm a)
  have hz (a : A) : equalityClass p (s a)⊆Z := by rw [← hfull]; exact (hword _ _ (hw a) (hwn a) (hwm a)).2
  have hcard (a : A) : (equalityClass p (s a)).card=2 := by
    rw [← hfull]; exact (hword _ _ (hw a) (hwn a) (hwm a)).1
  have hd : (↑(Finset.univ : Finset A) : Set A).PairwiseDisjoint (fun a => equalityClass p (s a)) := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    apply hab
    apply Subtype.ext
    exact (hsp a).symm.trans (((mem_equalityClass p _ _).mp hj).symm.trans (((mem_equalityClass p _ _).mp hj').trans (hsp b)))
  let Z' := (Finset.univ : Finset A).biUnion (fun a => equalityClass p (s a))
  have hZ : Z'⊆Z := by
    intro j hj
    obtain ⟨a,ha,hj'⟩ := Finset.mem_biUnion.mp hj
    exact hz a hj'
  have hcZ : Z'.card=2*Fintype.card A := by
    rw [Finset.card_biUnion hd]
    simp [hcard,mul_comm]
  have hcnt : 2*Fintype.card A≤Z.card := hcZ ▸ Finset.card_le_card hZ
  have hδ (a b : A) : w a (s b)=if a=b then 1 else 0 := by
    by_cases he : a=b
    · subst b; simp [hwa]
    · rw [if_neg he]
      by_contra hn
      have hp := (mem_equalityClass p _ _).mp (hfull a ▸ (mem_wordSupport _ _).mpr hn)
      exact he (Subtype.ext ((hsp a).symm.trans (hp.symm.trans (hsp b))))
  let n := Fintype.card A
  let e : Fin n≃A := (Fintype.equivFin A).symm
  let s' := s∘e
  let w' := w∘e
  have hδ' (a b : Fin n) : w' a (s' b)=if a=b then 1 else 0 := by
    change w (e a) (s (e b))=_
    rw [hδ]
    simp
  refine ⟨n,s',w',hcnt,fun a => hw (e a),hδ',?_,?_⟩
  · intro a j hj
    exact (mem_equalityClass p _ _).mp (hfull (e a) ▸ (mem_wordSupport _ _).mpr hj)
  · intro i x hx hmx
    by_cases hxn : x=0
    · rw [hxn]; exact Submodule.zero_mem _
    obtain ⟨j,hj⟩ := exists_nonzero_coord hxn
    have hpji := (mem_equalityClass p _ _).mp (mask_support_le p i x hmx ((mem_wordSupport _ _).mpr hj))
    have hmj : classMask p j x=x := by
      have he : classMask p j x=classMask p i x := by funext k; simp [classMask,hpji]
      exact he.trans hmx
    have hjA : j∈Act := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hmj,hj⟩
    let a : A := ⟨p j,Finset.mem_image.mpr ⟨j,hjA,rfl⟩⟩
    have hsai : p (s a)=p i := (hsp a).trans hpji
    have hmx' : classMask p (s a) x=x := by
      have he : classMask p (s a) x=classMask p i x := by funext k; simp [classMask,hsai]
      exact he.trans hmx
    let y := x-x (s a) • w a
    have hy : y∈D := D.sub_mem hx (D.smul_mem _ (hw a))
    have hym : classMask p (s a) y=y := by
      change classProj p (s a) (x-x (s a) • w a)=y
      rw [map_sub,map_smul,show classProj p (s a) x=x from hmx',show classProj p (s a) (w a)=w a from hwm a]
    have hy0 : y=0 := by
      by_contra hn
      have he := stationary_full_class p D hc (fun i x hx hxn hm => (hword i x hx hxn hm).1) (s a) y hy hn hym
      have h := (mem_wordSupport y (s a)).mp (he.symm ▸ (mem_equalityClass p (s a) (s a)).mpr rfl)
      exact h (by simp [y,hwa])
    have he : x=x (s a) • w a := sub_eq_zero.mp hy0
    let b := e.symm a
    have hb : w' b=w a := by simp [b,w']
    have hwr : w' b∈(anchorProjection s' w').range := by
      refine ⟨w' b,?_⟩
      change ∑ a,w' b (s' a) • w' a=w' b
      rw [Finset.sum_eq_single b]
      · simp [hδ']
      · intro k hk hkb; simp [hδ',Ne.symm hkb]
      · simp
    rw [he,← hb]
    exact Submodule.smul_mem _ _ hwr

#print axioms choose_stationary_anchors
end M3Pointcap
