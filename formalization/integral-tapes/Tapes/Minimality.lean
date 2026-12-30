module
public import Tapes.Registers

/-! Exact minimum among all finite, nonzero, four-register catalysts, over every field. -/
@[expose] public section
noncomputable section
namespace Tapes.Cycle
open Matrix Finset
open scoped Classical
variable {K V T : Type} [Field K] [AddCommGroup V] [Module K V]
variable {A B C D : Site K V T}

section
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

theorem closedLower [IsAlgClosed K] {F : X → Y → Z → W → K} {r : ℕ}
    (nz : Nonzero F) (ret : Returns F) (rank : hasRank F r) : 4 ≤ r := by
  obtain ⟨x,y,z,p,h⟩ := rank
  obtain ⟨A,B,C,D,hc⟩ := ret
  let U := (X ⊕ Y) ⊕ (Z ⊕ W)
  let e : X ↪ U := Function.Embedding.inl.trans Function.Embedding.inl
  let g : Y ↪ U := Function.Embedding.inr.trans Function.Embedding.inl
  let m : Z ↪ U := Function.Embedding.inl.trans Function.Embedding.inr
  let n : W ↪ U := Function.Embedding.inr.trans Function.Embedding.inr
  obtain ⟨hw,hn⟩ := toSites e g m n h hc nz
  exact atLeastFour _ _ _ _ hw hn

/-- Scalar extension can only add available local charts. The certificate,
including its nonzero coordinate, is mapped along the field embedding. -/
theorem arbitraryLower {F : X → Y → Z → W → K} {r : ℕ}
    (nz : Nonzero F) (ret : Returns F) (rank : hasRank F r) : 4 ≤ r := by
  let f := algebraMap K (AlgebraicClosure K)
  exact closedLower (nz.extend f) (ret.extend f) (rank.extend f)
end

open Tapes.Return

def send (K : Type) [Field K] : Chart K (Option Bit) := fun x a i =>
  Matrix.of fun r u => site K r u (i,a) x
def receive (K : Type) [Field K] : Chart K (Option Bit) := fun x a i =>
  Matrix.of fun r u => site K u r (i,a) x

theorem clipTag (A : Chart K (Option Bit)) (q : Tag Bit → Option Bit)
    (t : Tag Bit) (a : Option Bit) (i : Bit) :
    act A (fun s r => delta K r (q s)) t a i = A (q t) a i := by
  simp [act,delta,ite_smul]

theorem originalRoute (K : Type) [Field K] (a b c d : Option Bit) (i j k l : Bit) (t : Tag Bit) :
    loop (send K (ac t) a i) (send K (bd t) b j)
      (receive K (ac t) c k) (receive K (bd t) d l) =
      routed K (i,a) (j,b) (k,c) (l,d) t := by
  simp only [loop_four,send,receive,Matrix.of_apply,routed]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]

theorem returnsFour (K : Type) [Field K] :
    Returns (catalyst (X:=Bit) K) := by
  refine ⟨send K,send K,receive K,receive K,?_⟩
  intro a b c d i j k l
  let L : Tag Bit → Option Bit → K := fun t x => delta K x (ac t)
  let R : Tag Bit → Option Bit → K := fun t x => delta K x (bd t)
  have he (x y z p : Option Bit) :
      catalyst K x y z p = ∑ t, L t x * R t y * L t z * R t p := rfl
  rw [← regroup he]
  simp only [L,R,clipTag,originalRoute,exchange]
  by_cases e : i = k <;> simp [delta,pulse,e]

def possible (K : Type) [Field K] (r : ℕ) : Prop :=
  ∃ (X Y Z W : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (_ : Fintype W)
    (F : X → Y → Z → W → K), Nonzero F ∧ Returns F ∧ hasRank F r

/-- Every finite register size and every exact site-local linear map
are allowed. The same four-register tensor is required at the output. -/
theorem minimum (K : Type) [Field K] : IsLeast {r | possible K r} 4 := by
  constructor
  · refine ⟨Option Bit,Option Bit,Option Bit,Option Bit,inferInstance,inferInstance,
      inferInstance,inferInstance,catalyst K,?_,returnsFour K,?_⟩
    · let t : Tag Bit := .inl 0
      exact ⟨ac t,bd t,ac t,bd t,by rw [minor K t t]; simp⟩
    exact (binary K).1.1
  rintro r ⟨X,Y,Z,W,ix,iy,iz,iw,F,nz,ret,rk⟩
  exact arbitraryLower nz ret rk

end Tapes.Cycle
