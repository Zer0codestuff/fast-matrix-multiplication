import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Three distinct nonzero affine responder directions in a
two-dimensional response span have a single common 2×2 block.
Every response, including inactive/off-conic literal sites, is
then represented by two scalar multiples of that common block. -/
noncomputable section
open Classical
open scoped Matrix BigOperators
namespace M3Integration
variable {F:Type*} [Field F]

abbrev BlockPair (F:Type*) [Field F]:=Matrix (Fin 2) (Fin 2) F×Matrix (Fin 2) (Fin 2) F

def affineBlockPair (t:F) (B:Matrix (Fin 2) (Fin 2) F):BlockPair F:=(B,t • B)

theorem affineBlockPair_independent (t u:F) (htu:t≠u)
    (A B:Matrix (Fin 2) (Fin 2) F) (hA:A≠0) (hB:B≠0):
    LinearIndependent F (![affineBlockPair t A,affineBlockPair u B]:Fin 2→BlockPair F) := by
  have h0:affineBlockPair t A≠0:=fun hz=>hA (congrArg Prod.fst hz)
  apply (LinearIndependent.pair_iff' h0).mpr
  intro c h
  have h1:c • A=B:=congrArg Prod.fst h
  have h2:c • (t • A)=u • B:=congrArg Prod.snd h
  rw [smul_comm c t,h1] at h2
  have hz:(t-u) • B=0:=by rw [sub_smul,h2,sub_self]
  exact htu (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hB))

theorem common_affineBlockPair
    (R:Submodule F (BlockPair F)) (hR:Module.finrank F R≤2)
    (t u v:F) (htu:t≠u) (htv:t≠v) (huv:u≠v)
    (A B C:Matrix (Fin 2) (Fin 2) F) (hA:A≠0) (hB:B≠0) (hC:C≠0)
    (hRA:affineBlockPair t A∈R) (hRB:affineBlockPair u B∈R) (hRC:affineBlockPair v C∈R):
    ∀ x∈R,∃ a b:F,x=(a • C,b • C) := by
  let a:=affineBlockPair t A
  let b:=affineBlockPair u B
  have hLI:=affineBlockPair_independent t u htu A B hA hB
  have hspan:Submodule.span F (Set.range (![a,b]:Fin 2→BlockPair F))=R:=by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro x ⟨j,rfl⟩
      fin_cases j <;> assumption
    · rw [finrank_span_eq_card hLI,Fintype.card_fin]
      exact hR
  have hmem:affineBlockPair v C∈Submodule.span F (Set.range (![a,b]:Fin 2→BlockPair F)):=by
    rw [hspan]
    exact hRC
  obtain ⟨z,hz⟩:=(Submodule.mem_span_range_iff_exists_fun _).mp hmem
  have he:z 0 • a+z 1 • b=affineBlockPair v C:=by
    simpa [Fin.sum_univ_two] using hz
  have h1:z 0 • A+z 1 • B=C:=congrArg Prod.fst he
  have h2:(z 0*t) • A+(z 1*u) • B=v • C:=by
    have hh:=congrArg Prod.snd he
    simpa [a,b,affineBlockPair,smul_smul] using hh
  have haEq:((u-t)*z 0) • A=(u-v) • C:=by
    calc
      _=u • (z 0 • A+z 1 • B)-((z 0*t) • A+(z 1*u) • B):=by
        ext i j
        simp [smul_eq_mul,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
        ring
      _=_:=by rw [h1,h2,sub_smul]
  have hbEq:((u-t)*z 1) • B=(v-t) • C:=by
    calc
      _=((z 0*t) • A+(z 1*u) • B)-t • (z 0 • A+z 1 • B):=by
        ext i j
        simp [smul_eq_mul,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
        ring
      _=_:=by rw [h1,h2,sub_smul]
  have hz0:z 0≠0:=by
    intro hz
    rw [hz,mul_zero,zero_smul] at haEq
    exact (smul_ne_zero (sub_ne_zero.mpr huv) hC) haEq.symm
  have hz1:z 1≠0:=by
    intro hz
    rw [hz,mul_zero,zero_smul] at hbEq
    exact (smul_ne_zero (sub_ne_zero.mpr (Ne.symm htv)) hC) hbEq.symm
  have hα:(u-t)*z 0≠0:=mul_ne_zero (sub_ne_zero.mpr (Ne.symm htu)) hz0
  have hβ:(u-t)*z 1≠0:=mul_ne_zero (sub_ne_zero.mpr (Ne.symm htu)) hz1
  have hA':A=(((u-t)*z 0)⁻¹*(u-v)) • C:=by
    rw [←smul_smul,←haEq,smul_smul,inv_mul_cancel₀ hα,one_smul]
  have hB':B=(((u-t)*z 1)⁻¹*(v-t)) • C:=by
    rw [←smul_smul,←hbEq,smul_smul,inv_mul_cancel₀ hβ,one_smul]
  intro x hx
  rw [←hspan] at hx
  obtain ⟨q,hq⟩:=(Submodule.mem_span_range_iff_exists_fun _).mp hx
  have hh:q 0 • a+q 1 • b=x:=by simpa [Fin.sum_univ_two] using hq
  let α:=((u-t)*z 0)⁻¹*(u-v)
  let β:=((u-t)*z 1)⁻¹*(v-t)
  refine ⟨q 0*α+q 1*β,q 0*t*α+q 1*u*β,?_⟩
  rw [←hh]
  apply Prod.ext
  · change q 0 • A+q 1 • B=_
    rw [hA',hB',smul_smul,smul_smul,add_smul]
  · change q 0 • (t • A)+q 1 • (u • B)=_
    rw [hA',hB']
    simp [smul_smul,mul_assoc,add_smul,α,β]

set_option pp.fullNames true
#print axioms affineBlockPair_independent
#print axioms common_affineBlockPair
end M3Integration
