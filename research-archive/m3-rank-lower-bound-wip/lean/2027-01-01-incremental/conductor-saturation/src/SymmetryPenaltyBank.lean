import RankTwoLinearChart
import Mathlib.Data.Matrix.Basis
/-! Simultaneous symmetric matrix banks: the first reference (identity
or a rank-two normal chart) costs three literal coordinates. Two
independent tests of the other symmetry cost two more, in every field. -/
open scoped Matrix BigOperators
namespace M3Foundation
open Module M3Native
variable {K:Type*} [Field K]

abbrev PenaltyMat (K:Type*) := Matrix (Fin 3) (Fin 3) K

def symmetryDefect (A:PenaltyMat K) : PenaltyMat K→ₗ[K]PenaltyMat K where
  toFun C:=C*A-(C*A).transpose
  map_add' C D:=by rw [Matrix.add_mul,Matrix.transpose_add,add_sub_add_comm]
  map_smul' a C:=by rw [Matrix.smul_mul,Matrix.transpose_smul,smul_sub];rfl

def symmetryBank (A:PenaltyMat K):Submodule K (PenaltyMat K):=(symmetryDefect A).ker

theorem mem_symmetryBank_iff (A C:PenaltyMat K):
    C∈symmetryBank A↔∀ i j,(C*A) i j=(C*A) j i:=by
  constructor
  · intro h i j
    have hz:symmetryDefect A C=0:=h
    have hh:=congrFun (congrFun hz i) j
    change (C*A) i j-(C*A) j i=0 at hh
    exact sub_eq_zero.mp hh
  · intro h
    change symmetryDefect A C=0
    ext i j
    change (C*A) i j-(C*A) j i=0
    exact sub_eq_zero.mpr (h i j)

def upperSix (S:Submodule K (PenaltyMat K)):S→ₗ[K](Fin 6→K) where
  toFun C:=![C.val 0 0,C.val 0 1,C.val 0 2,C.val 1 1,C.val 1 2,C.val 2 2]
  map_add' C D:=by funext i;fin_cases i <;> rfl
  map_smul' c C:=by funext i;fin_cases i <;> rfl

theorem upperSix_dim_le_six (S:Submodule K (PenaltyMat K))
    (h10:∀ C∈S,C 1 0=C 0 1)
    (h20:∀ C∈S,C 2 0=0∨C 2 0=C 0 2)
    (h21:∀ C∈S,C 2 1=0∨C 2 1=C 1 2) : Module.finrank K S≤6:=by
  have hk:(upperSix S).ker=⊥:=by
    apply le_antisymm _ bot_le
    intro C hC
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hh:upperSix S C=0:=hC
    have h00:C.val 0 0=0:=congrFun hh 0
    have h01:C.val 0 1=0:=congrFun hh 1
    have h02:C.val 0 2=0:=congrFun hh 2
    have h11:C.val 1 1=0:=congrFun hh 3
    have h12:C.val 1 2=0:=congrFun hh 4
    have h22:C.val 2 2=0:=congrFun hh 5
    have h10':C.val 1 0=0:=(h10 _ C.property).trans h01
    have h20':C.val 2 0=0:=(h20 _ C.property).elim id (fun h=>h.trans h02)
    have h21':C.val 2 1=0:=(h21 _ C.property).elim id (fun h=>h.trans h12)
    ext i j
    fin_cases i <;> fin_cases j <;> assumption
  have hh:=LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  exact hh

theorem symmetryBank_one_le_six : Module.finrank K (symmetryBank (1:PenaltyMat K))≤6:=by
  apply upperSix_dim_le_six
  · intro C hC
    have h:=(mem_symmetryBank_iff _ _).mp hC 1 0
    simpa only [Matrix.mul_one] using h
  · intro C hC
    right
    have h:=(mem_symmetryBank_iff _ _).mp hC 2 0
    simpa only [Matrix.mul_one] using h
  · intro C hC
    right
    have h:=(mem_symmetryBank_iff _ _).mp hC 2 1
    simpa only [Matrix.mul_one] using h

theorem symmetryBank_rankTwo_iff (C:PenaltyMat K):
    C∈symmetryBank rankTwoDiag↔C 2 0=0∧C 2 1=0∧C 0 1=C 1 0:=by
  rw [mem_symmetryBank_iff]
  constructor
  · intro h
    have h0:=h 2 0
    have h1:=h 2 1
    have h2:=h 0 1
    simp [rankTwoDiag,Matrix.mul_diagonal] at h0 h1 h2
    exact ⟨h0,h1,h2⟩
  · rintro ⟨h20,h21,h01⟩ i j
    fin_cases i <;> fin_cases j <;> simp [rankTwoDiag,Matrix.mul_diagonal,h20,h21,h01]

theorem symmetryBank_rankTwo_le_six : Module.finrank K (symmetryBank (rankTwoDiag:PenaltyMat K))≤6:=by
  apply upperSix_dim_le_six
  · intro C hC
    exact ((symmetryBank_rankTwo_iff C).mp hC).2.2.symm
  · intro C hC
    exact Or.inl ((symmetryBank_rankTwo_iff C).mp hC).1
  · intro C hC
    exact Or.inl ((symmetryBank_rankTwo_iff C).mp hC).2.1

/-- The nonzero determinant of a triangular two-coordinate defect
probe certifies two independent image directions. -/
theorem symmetry_penalty_two_probes
    (S E:Submodule K (PenaltyMat K)) (hS:Module.finrank K S≤6)
    (hES:E≤S) (B:PenaltyMat K) (hEB:E≤symmetryBank B)
    (X Y:PenaltyMat K) (hX:X∈S) (hY:Y∈S) (i j k l:Fin 3)
    (hXi:symmetryDefect B X i j≠0) (hXk:symmetryDefect B X k l=0)
    (hYk:symmetryDefect B Y k l≠0):Module.finrank K E≤4:=by
  let f:S→ₗ[K]PenaltyMat K:=(symmetryDefect B).comp S.subtype
  have hx0:symmetryDefect B X≠0:=fun he=>hXi (congrFun (congrFun he i) j)
  have hy0:symmetryDefect B Y∉K∙(symmetryDefect B X):=by
    intro hy
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hy
    have hh:=congrFun (congrFun ha k) l
    change a*symmetryDefect B X k l=symmetryDefect B Y k l at hh
    rw [hXk,mul_zero] at hh
    exact hYk hh.symm
  have hspan:K∙(symmetryDefect B X)⊔K∙(symmetryDefect B Y)≤f.range:=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨X,hX⟩,rfl⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨Y,hY⟩,rfl⟩)
  have hr:=Submodule.finrank_mono hspan
  rw [Submodule.finrank_sup_span_singleton hy0,finrank_span_singleton hx0] at hr
  let g:E→ₗ[K]S:=Submodule.inclusion hES
  have hle:g.range≤f.ker:=by
    rintro C ⟨x,rfl⟩
    change symmetryDefect B x.val=0
    exact hEB x.property
  have hk:=Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hES)] at hk
  have hd:=f.finrank_range_add_finrank_ker
  omega

#print axioms symmetryBank_one_le_six
#print axioms symmetryBank_rankTwo_le_six
#print axioms symmetry_penalty_two_probes
end M3Foundation
