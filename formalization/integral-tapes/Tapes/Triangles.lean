module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! Border subrank of two disjoint W tensors over the complex numbers. -/
@[expose] public section
noncomputable section
namespace Tapes.Triangles
open Finset Metric Module
abbrev Tensor (q : ℕ) := Fin q → Fin q → Fin q → ℂ
abbrev Bank (q : ℕ) := Fin 2 → Fin q → ℂ

/-- Each of the six banks is arbitrary. Rows 0 and 1 belong to the two
summands. Capitals are the images of the distinguished (excited) vectors. -/
structure Maps (q : ℕ) where
  a : Bank q
  b : Bank q
  c : Bank q
  A : Bank q
  B : Bank q
  C : Bank q

variable {q : ℕ}

def out (p : Maps q) : Tensor q := fun i j k =>
  ∑ s, (p.A s i*p.b s j*p.c s k + p.a s i*p.B s j*p.c s k + p.a s i*p.b s j*p.C s k)

def unit (q : ℕ) : Tensor q := fun i j k => if i = j ∧ j = k then 1 else 0
def achievable (q : ℕ) := unit q ∈ closure (Set.range (@out q))

abbrev I := Fin 3
abbrev V := I → ℂ
abbrev S := ↥(sphere (0 : V) 1)
abbrev Aux := S × S × S

def dot (x a : V) := ∑ i, x i * a i

theorem annihilator (a : Bank 3) : ∃ x : S, ∀ s, dot x.val (a s) = 0 := by
  let L : V →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun x s => dot x (a s)
      map_add' := by intros; ext; simp [dot,add_mul,sum_add_distrib]
      map_smul' := by intros; ext; simp [dot,mul_assoc,mul_sum] }
  have ne : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [V,I])
  obtain ⟨x,h,nz⟩ := (Submodule.ne_bot_iff _).mp ne
  have E := LinearMap.mem_ker.mp h
  let u := (‖x‖ : ℂ)⁻¹
  have sph : u • x ∈ sphere (0 : V) 1 := by
    simp [u,norm_smul,norm_ne_zero_iff.mpr nz]
  exact ⟨⟨u • x,sph⟩,fun s => congrFun (show L (u • x) = 0 by rw [map_smul,E,smul_zero]) s⟩

def U (T : Tensor 3) (x : V) (j k : I) := ∑ i, x i * T i j k
def Vv (T : Tensor 3) (y : V) (i k : I) := ∑ j, y j * T i j k
def W (T : Tensor 3) (z : V) (i j : I) := ∑ k, z k * T i j k

def two (x a b : Bank 3) (u : V) (i j : I) :=
  dot u (x 0)*a 0 i*b 0 j + dot u (x 1)*a 1 i*b 1 j

theorem ux (p : Maps 3) (x : V) (h : ∀ s, dot x (p.a s) = 0) (j k : I) :
    U (out p) x j k = two p.A p.b p.c x j k := by
  have E : U (out p) x j k = ∑ s, (dot x (p.A s)*p.b s j*p.c s k +
      dot x (p.a s)*p.B s j*p.c s k + dot x (p.a s)*p.b s j*p.C s k) := by
    simp only [U,out,dot,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    ring
  rw [E]
  simp [h,two,Fin.sum_univ_succ]

theorem vy (p : Maps 3) (y : V) (h : ∀ s, dot y (p.b s) = 0) (i k : I) :
    Vv (out p) y i k = two p.B p.a p.c y i k := by
  have E : Vv (out p) y i k = ∑ s, (dot y (p.b s)*p.A s i*p.c s k +
      dot y (p.B s)*p.a s i*p.c s k + dot y (p.b s)*p.a s i*p.C s k) := by
    simp only [Vv,out,dot,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    ring
  rw [E]
  simp [h,two,Fin.sum_univ_succ]

theorem wz (p : Maps 3) (z : V) (h : ∀ s, dot z (p.c s) = 0) (i j : I) :
    W (out p) z i j = two p.C p.a p.b z i j := by
  have E : W (out p) z i j = ∑ s, (dot z (p.c s)*p.A s i*p.b s j +
      dot z (p.c s)*p.a s i*p.B s j + dot z (p.C s)*p.a s i*p.b s j) := by
    simp only [W,out,dot,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    ring
  rw [E]
  simp [h,two,Fin.sum_univ_succ]

def det (i j : I) (a b : V) := a i*b j - a j*b i

/-- A division-free identity for the three contracted matrices. -/
def relation (u v w : I → V) (i j k : I) :=
  det i j (u i) (v j) * w k k =
    det i j (u k) (v j) * w k i + det i j (u i) (v k) * w j k -
    det i j (u k) (v k) * w j i

set_option maxHeartbeats 1500000 in
theorem strip (p : Maps 3) (x y z : V) (i j k : I) :
    relation (two p.A p.b p.c x) (two p.B p.a p.c y) (two p.C p.a p.b z) i j k := by
  unfold relation det two
  ring

def Good (T : Tensor 3) (x y z : V) :=
  (∀ k, (∑ j, y j * U T x j k) = 0) ∧
  (∀ j, (∑ k, z k * U T x j k) = 0) ∧
  (∀ i, (∑ k, z k * Vv T y i k) = 0) ∧
  ∀ i j k, relation (U T x) (Vv T y) (W T z) i j k

private theorem leftZero (a b c : Bank 3) (u v : V) (h : ∀ s, dot v (b s) = 0) (k : I) :
    (∑ j, v j * two a b c u j k) = 0 := by
  calc
    _ = dot u (a 0)*dot v (b 0)*c 0 k + dot u (a 1)*dot v (b 1)*c 1 k := by
      simp [two,dot,Fin.sum_univ_succ]; ring
    _ = 0 := by simp [h]

private theorem rightZero (a b c : Bank 3) (u v : V) (h : ∀ s, dot v (c s) = 0) (j : I) :
    (∑ k, v k * two a b c u j k) = 0 := by
  calc
    _ = dot u (a 0)*b 0 j*dot v (c 0) + dot u (a 1)*b 1 j*dot v (c 1) := by
      simp [two,dot,Fin.sum_univ_succ]; ring
    _ = 0 := by simp [h]

theorem goodOut (p : Maps 3) : ∃ w : Aux, Good (out p) w.1.val w.2.1.val w.2.2.val := by
  obtain ⟨x,hx⟩ := annihilator p.a
  obtain ⟨y,hy⟩ := annihilator p.b
  obtain ⟨z,hz⟩ := annihilator p.c
  refine ⟨(x,y,z),?_⟩
  have E := funext fun j => funext (ux p _ hx j)
  have F := funext fun i => funext (vy p _ hy i)
  have G := funext fun i => funext (wz p _ hz i)
  unfold Good
  rw [E,F,G]
  exact ⟨leftZero _ _ _ _ _ hy,rightZero _ _ _ _ _ hz,rightZero _ _ _ _ _ hz,strip p _ _ _⟩

def locus := {p : Tensor 3 × Aux | Good p.1 p.2.1.val p.2.2.1.val p.2.2.2.val}

set_option maxHeartbeats 1500000 in
theorem closedLocus : IsClosed locus := by
  have hx (i : I) : Continuous (fun p : Tensor 3 × Aux => p.2.1.val i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd.fst)
  have hy (i : I) : Continuous (fun p : Tensor 3 × Aux => p.2.2.1.val i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd.snd.fst)
  have hz (i : I) : Continuous (fun p : Tensor 3 × Aux => p.2.2.2.val i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd.snd.snd)
  simp only [locus,Good,Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  all_goals
    repeat' (apply isClosed_iInter; intro)
    apply isClosed_eq
    all_goals
      try simp only [det,U,Vv,W]
      repeat' first | apply Continuous.mul | apply Continuous.sub | apply Continuous.add | exact continuous_const
      all_goals first | exact hx _ | exact hy _ | exact hz _ | fun_prop

theorem limitGood (h : achievable 3) : ∃ w : Aux, Good (unit 3) w.1.val w.2.1.val w.2.2.val := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have sub : Set.range (@out 3) ⊆ Prod.fst '' locus := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨w,hw⟩ := goodOut p
    exact ⟨(out p,w),hw,rfl⟩
  obtain ⟨⟨t,w⟩,hw,eq⟩ := closure_minimal sub (isClosedMap_fst_of_compactSpace _ closedLocus) h
  change t = unit 3 at eq
  subst t
  exact ⟨w,hw⟩

private theorem unitU (x : V) (j k : I) :
    U (unit 3) x j k = if j = k then x j else 0 := by
  unfold U
  rw [sum_eq_single j]
  · simp [unit]
  · intro i _ ne; simp [unit,ne]
  simp

private theorem unitV (y : V) (i k : I) :
    Vv (unit 3) y i k = if i = k then y i else 0 := by
  unfold Vv
  rw [sum_eq_single i]
  · simp [unit]
  · intro j _ ne; simp [unit,Ne.symm ne]
  simp

private theorem unitW (z : V) (i j : I) :
    W (unit 3) z i j = if i = j then z j else 0 := by
  unfold W
  rw [sum_eq_single j]
  · simp [unit]
  · intro k _ ne; simp [unit,Ne.symm ne]
  simp

private theorem nonzero (x : S) : ∃ i, x.val i ≠ 0 := by
  have H := x.property
  by_contra! h
  have E : x.val = 0 := funext h
  simp [E] at H

theorem impossible : ¬achievable 3 := by
  intro h
  obtain ⟨⟨x,y,z⟩,xy,xz,yz,rel⟩ := limitGood h
  obtain ⟨i,hi⟩ := nonzero x
  obtain ⟨j,hj⟩ := nonzero y
  obtain ⟨k,hk⟩ := nonzero z
  have ij : i ≠ j := by
    rintro rfl
    have H := xy i
    simp [unitU,hi,hj] at H
  have ik : i ≠ k := by
    rintro rfl
    have H := xz i
    simp [unitU,hi,hk] at H
  have jk : j ≠ k := by
    rintro rfl
    have H := yz j
    simp [unitV,hj,hk] at H
  have E := rel i j k
  simp [relation,det,unitU,unitV,unitW,ij,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk,hi,hj,hk] at E

theorem truncate (h : achievable q) (e : I ↪ Fin q) : achievable 3 := by
  let f : Tensor q → Tensor 3 := fun t i j k => t (e i) (e j) (e k)
  have cont : Continuous f := by unfold f; fun_prop
  have sub : Set.range (@out q) ⊆ f ⁻¹' closure (Set.range (@out 3)) := by
    rintro _ ⟨p,rfl⟩
    let r := fun a : Bank q => fun s i => a s (e i)
    exact subset_closure ⟨⟨r p.a,r p.b,r p.c,r p.A,r p.B,r p.C⟩,rfl⟩
  have H : f (unit q) ∈ closure (Set.range (@out 3)) :=
    closure_minimal sub (isClosed_closure.preimage cont) h
  have E : f (unit q) = unit 3 := by
    funext i j k
    simp [f,unit,e.injective.eq_iff]
  rwa [E] at H

theorem lower : unit 2 ∈ Set.range (@out 2) := by
  let d : Bank 2 := fun s i => if s = i then 1 else 0
  refine ⟨⟨d,d,d,d,0,0⟩,?_⟩
  funext i j k
  unfold out
  rw [sum_eq_single i]
  · by_cases h : i = j
    · subst j; simp [unit,d]
    simp [unit,d,h]
  · intro s _ ne; simp [d,ne]
  simp

/-- Both the ordinary and Euclidean border subranks of W ⊕ W are exactly two. -/
theorem exactTwo : IsGreatest {q | unit q ∈ Set.range (@out q)} 2 ∧
    IsGreatest {q | achievable q} 2 := by
  have up (n : ℕ) (h : achievable n) : n ≤ 2 := by
    by_contra! bigger
    exact impossible (truncate h (Fin.castLEEmb bigger))
  exact ⟨⟨lower,fun n h => up n (subset_closure h)⟩,subset_closure lower,fun n h => up n h⟩

end Tapes.Triangles
