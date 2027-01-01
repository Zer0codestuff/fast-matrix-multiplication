import BlockCompressionRank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-! Singular-net terminal without an additional cubic normal form.
The rank-two reference symmetrizer gives all blocks [A,lambda b;
lambda l^T,0] where l·b=0. Singularity then forces A b∈span b,
including at lambda=0 by translating by one nonzero lambda block. -/
open scoped BigOperators
namespace M3Foundation
variable {K : Type*} [Field K]
abbrev Mat3 (K : Type*) := Matrix (Fin 3) (Fin 3) K

def aligned (b0 b1 l0 l1 : K) (T : Mat3 K) (c : K) : Prop :=
    T 0 2=c*b0 ∧ T 1 2=c*b1 ∧ T 2 0=c*l0 ∧ T 2 1=c*l1 ∧ T 2 2=0

def compressionScalar (b0 b1 l0 l1 : K) (T : Mat3 K) : K :=
    l0*(T 0 0*b0+T 0 1*b1)+l1*(T 1 0*b0+T 1 1*b1)

theorem aligned_det (b0 b1 l0 l1 : K) (T : Mat3 K) (c : K)
    (hb : l0*b0+l1*b1=0) (hT : aligned b0 b1 l0 l1 T c) :
    T.det=c*c*compressionScalar b0 b1 l0 l1 T := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hT
  rw [Matrix.det_fin_three,h0,h1,h2,h3,h4]
  unfold compressionScalar
  linear_combination -(c*c*(T 0 0+T 1 1))*hb

theorem aligned_add (b0 b1 l0 l1 : K) (T T' : Mat3 K) (c c' : K)
    (hT : aligned b0 b1 l0 l1 T c) (hT' : aligned b0 b1 l0 l1 T' c') :
    aligned b0 b1 l0 l1 (T+T') (c+c') := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hT
  obtain ⟨h0',h1',h2',h3',h4'⟩ := hT'
  simp [aligned,Matrix.add_apply,h0,h1,h2,h3,h4,h0',h1',h2',h3',h4',add_mul]

theorem compressionScalar_add (b0 b1 l0 l1 : K) (T T' : Mat3 K) :
    compressionScalar b0 b1 l0 l1 (T+T')=
      compressionScalar b0 b1 l0 l1 T+compressionScalar b0 b1 l0 l1 T' := by
  simp only [compressionScalar,Matrix.add_apply]
  ring

theorem all_aligned_compressionScalar_zero (N : Submodule K (Mat3 K))
    (b0 b1 l0 l1 : K) (hb : l0*b0+l1*b1=0)
    (hsing : ∀ T∈N,T.det=0)
    (halign : ∀ T∈N,∃ c,aligned b0 b1 l0 l1 T c)
    (hnonzero : ∃ T∈N,∃ c≠(0:K),aligned b0 b1 l0 l1 T c) :
    ∀ T∈N,compressionScalar b0 b1 l0 l1 T=0 := by
  obtain ⟨T0,hT0,c0,hc0,hal0⟩ := hnonzero
  have hz (T : Mat3 K) (hT : T∈N) (c : K) (hc : c≠0)
      (ha : aligned b0 b1 l0 l1 T c) : compressionScalar b0 b1 l0 l1 T=0 := by
    have he := aligned_det b0 b1 l0 l1 T c hb ha
    rw [hsing T hT] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hc hc)
  intro T hT
  obtain ⟨c,ha⟩ := halign T hT
  by_cases hc : c=0
  · have hh := hz (T+T0) (N.add_mem hT hT0) (c+c0) (by simpa [hc] using hc0)
      (aligned_add b0 b1 l0 l1 T T0 c c0 ha hal0)
    rwa [compressionScalar_add,hz T0 hT0 c0 hc0 hal0,add_zero] at hh
  · exact hz T hT c hc ha

theorem two_coordinate_null_line (b0 b1 l0 l1 x0 x1 : K)
    (hb : b0≠0∨b1≠0) (hl : l0≠0∨l1≠0)
    (hbl : l0*b0+l1*b1=0) (hxl : l0*x0+l1*x1=0) :
    ∃ c : K,x0=c*b0 ∧ x1=c*b1 := by
  by_cases h0 : b0=0
  · have h1 := hb.resolve_left (by simpa using h0)
    have hl1 : l1=0 := by
      simp [h0,mul_eq_zero,h1] at hbl
      exact hbl
    have hl0 := hl.resolve_right (by simpa using hl1)
    have hx0 : x0=0 := by simpa [hl1,mul_eq_zero,hl0] using hxl
    refine ⟨x1/b1,by simp [h0,hx0],?_⟩
    field_simp [h1]
  · have hl1 : l1≠0 := by
      intro he
      have hl0 := hl.resolve_right (by simpa using he)
      have hb0 : b0=0 := by simpa [he,mul_eq_zero,hl0] using hbl
      exact h0 hb0
    refine ⟨x0/b0,?_ ,?_⟩
    · field_simp [h0]
    · have he : l1*(b0*x1-b1*x0)=0 := by
        linear_combination b0*hxl-x0*hbl
      have hz := (mul_eq_zero.mp he).resolve_left hl1
      field_simp [h0]
      linear_combination hz

theorem aligned_mulVec_compression (b0 b1 l0 l1 : K) (T : Mat3 K) (c : K)
    (hb : b0≠0∨b1≠0) (hl : l0≠0∨l1≠0) (hbl : l0*b0+l1*b1=0)
    (ha : aligned b0 b1 l0 l1 T c) (hzero : compressionScalar b0 b1 l0 l1 T=0)
    (w : Fin 3→K) (hw : l0*w 0+l1*w 1=0) :
    ∃ a : K,T.mulVec w= a•(![b0,b1,0] : Fin 3→K) := by
  obtain ⟨d,h0,h1⟩ := two_coordinate_null_line b0 b1 l0 l1 (w 0) (w 1) hb hl hbl hw
  obtain ⟨e,he0,he1⟩ := two_coordinate_null_line b0 b1 l0 l1
    (T 0 0*b0+T 0 1*b1) (T 1 0*b0+T 1 1*b1) hb hl hbl hzero
  obtain ⟨h02,h12,h20,h21,h22⟩ := ha
  refine ⟨d*e+c*w 2,?_⟩
  funext i
  fin_cases i
  · change T.mulVec w 0 = (d*e+c*w 2)*b0
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,h0,h1,h02]
    linear_combination d*he0
  · change T.mulVec w 1 = (d*e+c*w 2)*b1
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,h0,h1,h12]
    linear_combination d*he1
  · change T.mulVec w 2 = (d*e+c*w 2)*0
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,h20,h21,h22,h0,h1]
    linear_combination (c*d)*hbl

#print axioms all_aligned_compressionScalar_zero
#print axioms aligned_mulVec_compression
end M3Foundation

namespace M3Foundation
variable {K : Type*} [Field K]
def alignedInputForm (l0 l1 : K) : (Fin 3→K)→ₗ[K] K where
  toFun x := l0*x 0+l1*x 1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem alignedInputForm_ker_finrank (l0 l1 : K) (hl : l0≠0∨l1≠0) :
    Module.finrank K (alignedInputForm l0 l1).ker=2 := by
  let f := alignedInputForm l0 l1
  change Module.finrank K f.ker=2
  have hs : Function.Surjective f := by
    intro a
    by_cases h0 : l0=0
    · have h1 := hl.resolve_left (by simpa using h0)
      refine ⟨![0,a/l1,0],?_⟩
      change l0*0+l1*(a/l1)=a
      field_simp [h1] <;> ring
    · refine ⟨![a/l0,0,0],?_⟩
      change l0*(a/l0)+l1*0=a
      field_simp [h0] <;> ring
  have he := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  omega

theorem singular_aligned_net_block_rank_le_four (N : Submodule K (Mat3 K))
    (b0 b1 l0 l1 : K) (hb : b0≠0∨b1≠0) (hl : l0≠0∨l1≠0)
    (hbl : l0*b0+l1*b1=0) (hsing : ∀ T∈N,T.det=0)
    (halign : ∀ T∈N,∃ c,aligned b0 b1 l0 l1 T c)
    (hnonzero : ∃ T∈N,∃ c≠(0:K),aligned b0 b1 l0 l1 T c)
    (A B C D : Mat3 K) (hA : A∈N) (hB : B∈N) (hC : C∈N) (hD : D∈N) :
    Module.finrank K (mixedPairBlock A.mulVecLin B.mulVecLin C.mulVecLin D.mulVecLin).range≤4 := by
  let H := (alignedInputForm l0 l1).ker
  let v : Fin 3→K := ![b0,b1,0]
  let L : Submodule K (Fin 3→K) := K∙v
  have hv : v≠0 := by
    intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    change b0=0 at h0
    change b1=0 at h1
    exact (hb.resolve_left (by simpa using h0)) h1
  have hmap (T : Mat3 K) (hT : T∈N) : H.map T.mulVecLin≤L := by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩ := halign T hT
    have hz := all_aligned_compressionScalar_zero N b0 b1 l0 l1 hbl hsing halign hnonzero T hT
    obtain ⟨a,ha⟩ := aligned_mulVec_compression b0 b1 l0 l1 T c hb hl hbl hc hz x hx
    exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩
  exact mixedPairBlock_rank_of_compression _ _ _ _ H L (by simp)
    (alignedInputForm_ker_finrank l0 l1 hl) (finrank_span_singleton hv)
    (hmap A hA) (hmap B hB) (hmap C hC) (hmap D hD)

#print axioms singular_aligned_net_block_rank_le_four
end M3Foundation
