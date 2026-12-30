module
public import Tapes.Minimality

/-! Every one-site flattening of an exact nonzero catalyst has rank at least two.
There is no bound on its tensor rank or register dimensions. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset Module
open scoped Classical
variable {K X Y Z W : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  {F : X → Y → Z → W → K}

def rotate (F : X → Y → Z → W → K) (y : Y) (z : Z) (w : W) (x : X) := F x y z w
def marginal (F : X → Y → Z → W → K) : Matrix (X × Y × Z) W K :=
  Matrix.of fun u w => F u.1 u.2.1 u.2.2 w

omit [Fintype X] [Fintype Y] [Fintype Z] [Fintype W] in
theorem Nonzero.rotate (h : Nonzero F) : Nonzero (rotate F) := by
  obtain ⟨x,y,z,w,hn⟩ := h
  exact ⟨y,z,w,x,hn⟩

theorem Returns.rotate (h : Returns F) : Returns (rotate F) := by
  obtain ⟨A,B,C,D,h⟩ := h
  refine ⟨B,C,D,A,?_⟩
  intro b c d a j k l i
  simp only [Cycle.rotate,loop_rot (A _ a i)]
  have he := h a b c d i j k l
  rw [sum_comm] at he
  conv at he =>
    lhs
    arg 2
    ext y
    rw [sum_comm]
    arg 2
    ext z
    rw [sum_comm]
  rw [he]
  simp [pulse,and_comm,eq_comm]

theorem no_separated_site (hn : Nonzero F) (hr : Returns F)
    (u : X × Y × Z → K) (v : W → K) (hs : ∀ a b c d, F a b c d = v d * u (a,b,c)) : False := by
  let j := algebraMap K (AlgebraicClosure K)
  let U := (X ⊕ Y) ⊕ (Z ⊕ W)
  let a : X ↪ U := Function.Embedding.inl.trans Function.Embedding.inl
  let b : Y ↪ U := Function.Embedding.inr.trans Function.Embedding.inl
  let c : Z ↪ U := Function.Embedding.inl.trans Function.Embedding.inr
  let d : W ↪ U := Function.Embedding.inr.trans Function.Embedding.inr
  let x (t : X × Y × Z) (r : X) := if t.1 = r then j (u t) else 0
  let y (t : X × Y × Z) (s : Y) : AlgebraicClosure K := if t.2.1 = s then 1 else 0
  let z (t : X × Y × Z) (q : Z) : AlgebraicClosure K := if t.2.2 = q then 1 else 0
  let p (_ : X × Y × Z) (w : W) := j (v w)
  have he (r : X) (s : Y) (q : Z) (w : W) :
      extend j F r s q w = ∑ t, x t r * y t s * z t q * p t w := by
    simp [extend,hs,Fintype.sum_prod_type,x,y,z,p,ite_mul,mul_ite,mul_comm]
  obtain ⟨_,_,_,_,h⟩ := hr.extend j
  obtain ⟨work,live⟩ := toSites a b c d he h (hn.extend j)
  exact noScalar work live ⟨includeTag d (j ∘ v),fun _ => ⟨1,one_smul _ _⟩⟩

theorem lastRank (hn : Nonzero F) (hr : Returns F) : 2 ≤ (marginal F).rank := by
  by_contra hl
  obtain ⟨x,y,z,w,h⟩ := hn
  let M := marginal F
  have hw : M.col w ≠ 0 := fun he => h (congrFun he (x,y,z))
  have mem (i : W) : M.col i ∈ M.mulVecLin.range := ⟨_,M.mulVec_single_one i⟩
  have eq : K ∙ M.col w = M.mulVecLin.range := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem w))
    rw [finrank_range_mulVecLin,finrank_span_singleton hw]
    exact Nat.le_of_lt_succ (lt_of_not_ge hl)
  have hcol (i : W) : M.col i ∈ K ∙ M.col w := eq.symm ▸ mem i
  choose v hv using fun i => Submodule.mem_span_singleton.mp (hcol i)
  exact no_separated_site ⟨x,y,z,w,h⟩ hr (M.col w) v
    (fun a b c d => (congrFun (hv d) (a,b,c)).symm)

/-- The four matrices have column sets W, X, Y and Z respectively. -/
theorem allMarginals (hn : Nonzero F) (hr : Returns F) :
    2 ≤ (marginal F).rank ∧ 2 ≤ (marginal (rotate F)).rank ∧
    2 ≤ (marginal (rotate (rotate F))).rank ∧
    2 ≤ (marginal (rotate (rotate (rotate F)))).rank :=
  ⟨lastRank hn hr,lastRank hn.rotate hr.rotate,lastRank hn.rotate.rotate hr.rotate.rotate,
    lastRank hn.rotate.rotate.rotate hr.rotate.rotate.rotate⟩

end Tapes.Cycle
