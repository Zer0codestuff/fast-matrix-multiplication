import Mathlib.Tactic.IntervalCases
import BR09TerminalSpecializePack


/- SOURCE R09ThinBasis.lean -/
namespace M3Graph.R09Loc
open M3MixedLaurent M3R09Linear
open scoped BigOperators
variable {K:Type*} [Field K] [M3R09Linear.LinearCertificate]

theorem zip_fst_mem {A B:Type*} (L:List A) (M:List B) (p:A×B) (h:p∈L.zip M):p.1∈L:=by
  induction L generalizing M with
  | nil=>simp at h
  | cons a as ih=>
    cases M with
    | nil=>simp at h
    | cons b bs=>
      simp only [List.zip_cons_cons,List.mem_cons] at h
      rcases h with rfl|h
      · simp
      · exact List.mem_cons.mpr (Or.inr (ih bs h))

theorem list_sum_map_zero {A:Type*} (L:List A) (g:A→K) (h:∀a∈L,g a=0):
    (L.map g).sum=0:=by
  induction L with
  | nil=>rfl
  | cons a as ih=>simp [h a (by simp),ih (fun u hu=>h u (by simp [hu]))]

def freeBoundsCheck (s:Nat):Bool:=(spaceAt s).free.all fun j=>j<9
theorem freeBound0:freeBoundsCheck 0=true:=by decide
theorem freeBound1:freeBoundsCheck 1=true:=by decide
theorem freeBound2:freeBoundsCheck 2=true:=by decide
theorem freeBound3:freeBoundsCheck 3=true:=by decide
theorem freeBound4:freeBoundsCheck 4=true:=by decide
theorem freeBound5:freeBoundsCheck 5=true:=by decide
theorem freeBound6:freeBoundsCheck 6=true:=by decide
theorem freeBound7:freeBoundsCheck 7=true:=by decide
theorem freeBound8:freeBoundsCheck 8=true:=by decide
theorem freeBound9:freeBoundsCheck 9=true:=by decide
theorem freeBound10:freeBoundsCheck 10=true:=by decide
theorem freeBound11:freeBoundsCheck 11=true:=by decide
theorem freeBound12:freeBoundsCheck 12=true:=by decide
theorem freeBound13:freeBoundsCheck 13=true:=by decide
theorem freeBound14:freeBoundsCheck 14=true:=by decide
theorem freeBound15:freeBoundsCheck 15=true:=by decide
theorem freeBound16:freeBoundsCheck 16=true:=by decide
theorem freeBound17:freeBoundsCheck 17=true:=by decide
theorem freeBound18:freeBoundsCheck 18=true:=by decide
theorem freeBound19:freeBoundsCheck 19=true:=by decide
theorem freeBound20:freeBoundsCheck 20=true:=by decide
theorem freeBound21:freeBoundsCheck 21=true:=by decide
theorem freeBound22:freeBoundsCheck 22=true:=by decide
theorem freeBound23:freeBoundsCheck 23=true:=by decide
theorem freeBound24:freeBoundsCheck 24=true:=by decide
theorem freeBound25:freeBoundsCheck 25=true:=by decide
theorem freeBound26:freeBoundsCheck 26=true:=by decide
theorem freeBound27:freeBoundsCheck 27=true:=by decide
theorem freeBound28:freeBoundsCheck 28=true:=by decide
theorem freeBound29:freeBoundsCheck 29=true:=by decide
theorem freeBound30:freeBoundsCheck 30=true:=by decide
theorem freeBound31:freeBoundsCheck 31=true:=by decide
theorem freeBound32:freeBoundsCheck 32=true:=by decide
theorem freeBound33:freeBoundsCheck 33=true:=by decide
theorem freeBound34:freeBoundsCheck 34=true:=by decide
theorem freeBound35:freeBoundsCheck 35=true:=by decide
theorem freeBound36:freeBoundsCheck 36=true:=by decide
theorem freeBound37:freeBoundsCheck 37=true:=by decide
theorem freeBound38:freeBoundsCheck 38=true:=by decide
theorem freeBounds (s:Nat) (hs:s<39) (j:Nat) (hj:j∈(spaceAt s).free):j<9:=by
  have he:freeBoundsCheck s=true:=by
    interval_cases s
    · exact freeBound0
    · exact freeBound1
    · exact freeBound2
    · exact freeBound3
    · exact freeBound4
    · exact freeBound5
    · exact freeBound6
    · exact freeBound7
    · exact freeBound8
    · exact freeBound9
    · exact freeBound10
    · exact freeBound11
    · exact freeBound12
    · exact freeBound13
    · exact freeBound14
    · exact freeBound15
    · exact freeBound16
    · exact freeBound17
    · exact freeBound18
    · exact freeBound19
    · exact freeBound20
    · exact freeBound21
    · exact freeBound22
    · exact freeBound23
    · exact freeBound24
    · exact freeBound25
    · exact freeBound26
    · exact freeBound27
    · exact freeBound28
    · exact freeBound29
    · exact freeBound30
    · exact freeBound31
    · exact freeBound32
    · exact freeBound33
    · exact freeBound34
    · exact freeBound35
    · exact freeBound36
    · exact freeBound37
    · exact freeBound38
  exact of_decide_eq_true (List.all_eq_true.mp he j hj)

theorem exists_nonzero_free (x:Fin 3→K) (hx:∀i,x i≠0) (D:LiteralChart x)
    (t:Fin 3) (i:Fin 21):
    ∃j:Fin 9,j.val∈(spaceAt (3*slotOfLabel i+t.val)).free∧D.bank t i j.val≠0:=by
  classical
  by_contra hn
  push_neg at hn
  let s:=3*slotOfLabel i+t.val
  have hs:s<39:=by
    have hh:slotOfLabel i≤12:=min_le_right _ _
    dsimp [s]
    omega
  obtain ⟨j,hj⟩:=D.nonzero t i
  rw [actual_basis_coordinate x hx D t i j] at hj
  apply hj
  apply list_sum_map_zero
  intro a ha
  have hm:a.1∈(spaceAt s).free:=zip_fst_mem _ _ a ha
  have hb:=freeBounds s hs a.1 hm
  rw [hn ⟨a.1,hb⟩ hm,mul_zero]

end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.exists_nonzero_free
