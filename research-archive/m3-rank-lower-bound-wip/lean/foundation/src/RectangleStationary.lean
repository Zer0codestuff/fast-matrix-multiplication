import StationaryRepresentative
import RankOnePairSlice
import StationaryLift
import AnchorSelection
/-! Stationary normalized conductor sections lift to disjoint zero-column
pairs of the original length-21 offender. -/
open scoped BigOperators Matrix
namespace M3Foundation
variable {K P Q S I : Type*} [Field K] [Fintype P] [Fintype S]

def MatrixTape.maskForm [Fintype Q] [Fintype I] (T : MatrixTape K P Q S I) (eta : Q→K) (i : I) :
    (P→K)→ₗ[K] K := (LinearMap.proj i).comp (T.maskLin eta)

theorem MatrixTape.rescaleU_gamma (T : MatrixTape K P Q S I) (c : I→K) (C : Matrix P S K) (i : I) :
    (T.rescaleU c).gamma C i=c i*T.gamma C i := by
  change (∑ p,∑ s,C p s*(c i*T.W i s p))=c i*(∑ p,∑ s,C p s*T.W i s p)
  simp_rw [Finset.mul_sum]
  congr 1
  funext p
  congr 1
  funext s
  ring
end M3Foundation

namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty P] [Nonempty Q] [Nonempty S] [DecidableEq I]

noncomputable def zeroRetained (T : MatrixTape K (Option P) Q S I) (J : Pivot T) : Finset ↥(pivotRetained T J) := by
  classical exact Finset.univ.filter (fun i => dColumn T i.val=0)

theorem zeroRetained_card {T : MatrixTape K (Option P) Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (J : Pivot T) : (zeroRetained T J).card≤9 := by
  classical
  let G := (zeroRetained T J).image Subtype.val
  have he : G.card=(zeroRetained T J).card := Finset.card_image_of_injective _ Subtype.val_injective
  rw [← he]
  apply offender_zero_columns_cap h hp hq hs (by omega) G
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact (Finset.mem_filter.mp hj).2

/-- The statement contains actual normalization and generic class-cap
hypotheses, not a presumed stationary lift. This is derived from the
separately checked rank-one exact slice and original missing-pivot identity. -/
theorem rectangle_stationary_word
    {T : MatrixTape K (Option P) Q S I} (h : T.IsMinimal)
    (hp : Fintype.card P=2) (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4)
    (J : Pivot T) (eta : P→K) (heta : eta≠0) (u₀ : S→K)
    (c : ↥(pivotRetained T J)→K) (hc : ∀ i,c i≠0)
    (h1 : ∀ i,((pivotTape T J).rotate.rotate.rescaleU c).maskLin eta u₀ i=1)
    (he : ∀ i,(((pivotTape T J).rotate.rotate.rescaleU c).U i).mulVec eta≠0)
    (hclass : ∀ i,(equalityClass (((pivotTape T J).rotate.rotate.rescaleU c).maskForm eta) i).card≤2)
    (i : ↥(pivotRetained T J)) (w : ↥(pivotRetained T J)→K)
    (hw : w∈((pivotTape T J).rotate.rotate.rescaleU c).conductorD eta) (hwn : w≠0)
    (hm : classMask (((pivotTape T J).rotate.rotate.rescaleU c).maskForm eta) i w=w) :
    (wordSupport w).card=2 ∧ wordSupport w⊆zeroRetained T J := by
  classical
  let R := (pivotTape T J).rotate.rotate.rescaleU c
  have hR : R.BrentExact := (pivotTape_exact h.1 J).rotate.rotate.rescaleU c hc
  have hcW : wordSupport w⊆equalityClass (R.maskForm eta) i := mask_support_le _ _ _ hm
  obtain ⟨k,hk⟩ := exists_nonzero_coord hwn
  have hki := (mem_equalityClass (R.maskForm eta) i k).mp (hcW ((mem_wordSupport _ _).mpr hk))
  have hloc (j : ↥(pivotRetained T J)) (hj : w j≠0) (u : S→K) :
      R.maskLin eta u j=R.maskLin eta u k := by
    have hj' := (mem_equalityClass (R.maskForm eta) i j).mp (hcW ((mem_wordSupport _ _).mpr hj))
    exact LinearMap.congr_fun (hj'.trans hki.symm) u
  obtain ⟨b,hb,hB⟩ := hR.stationary_rep_outer eta heta u₀ h1 w hw k hk hloc
  let B := Matrix.vecMulVec ((R.U k).mulVec eta) b
  have hBw : R.gamma B=w := hB
  have hsup : ∀ l∉wordSupport w,R.gamma B l=0 := by
    intro l hl
    rw [hBw]
    exact not_ne_iff.mp (fun hn => hl ((mem_wordSupport _ _).mpr hn))
  have hcard : (wordSupport w).card≤2 := (Finset.card_le_card hcW).trans (hclass i)
  obtain ⟨hcard2,hrows⟩ := rankOne_pair_slice_rows hR hp ((R.U k).mulVec eta) b (he k) hb (wordSupport w) hcard hsup
  have hcard' : 1<(wordSupport w).card := by omega
  obtain ⟨l,hl,m,hm',hlm⟩ := Finset.one_lt_card.mp hcard'
  have hpair : wordSupport w={l,m} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> assumption
    · rw [hcard2]; simp [hlm]
  have hβ (l : ↥(pivotRetained T J)) : R.gamma B l=c l*T.beta B l.val := by
    rw [show R=(pivotTape T J).rotate.rotate.rescaleU c from rfl,MatrixTape.rescaleU_gamma]
    rfl
  have hβl : T.beta B l.val≠0 := by
    intro hz
    have hh := (mem_wordSupport w l).mp hl
    rw [← hBw,hβ,hz,mul_zero] at hh
    exact hh rfl
  have hβm : T.beta B m.val≠0 := by
    intro hz
    have hh := (mem_wordSupport w m).mp hm'
    rw [← hBw,hβ,hz,mul_zero] at hh
    exact hh rfl
  have hrest (j : I) (hj : j∈pivotRetained T J) (hjl : j≠l.val) (hjm : j≠m.val) : T.beta B j=0 := by
    let a : ↥(pivotRetained T J) := ⟨j,hj⟩
    have ha : a∉wordSupport w := by
      rw [hpair]
      simp [show a≠l from fun he => hjl (congrArg Subtype.val he),show a≠m from fun he => hjm (congrArg Subtype.val he)]
    have hh := hsup a ha
    rw [hβ] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hc a)
  have hrow : rowPoint T b {l.val,m.val} := by
    intro j hj p
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hrows l hl p)
      exact ⟨a,fun q => (congrFun ha q).symm⟩
    · obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (hrows m hm' p)
      exact ⟨a,fun q => (congrFun ha q).symm⟩
  obtain ⟨hzl,hzm⟩ := stationary_pair_lift h hp hq hs hr h4 J B b hb l.val m.val l.property m.property
    (fun he => hlm (Subtype.ext he)) hβl hβm hrest hrow
  refine ⟨hcard2,?_⟩
  intro a ha
  rw [hpair] at ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · simp [zeroRetained,hzl]
  · simp [zeroRetained,hzm]

#print axioms MatrixTape.rescaleU_gamma
#print axioms zeroRetained_card
#print axioms rectangle_stationary_word
end M3Native
