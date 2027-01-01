import M2DetPolar
import CNoConicProof07

/-! Select the actual four literal dual coefficient tests and keep
the two complementary labels in the original finite bank. This
is not an assumption of a coordinate-normalized decomposition. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K I:Type*} [Field K] [Fintype I] [DecidableEq I]
local notation "M2Tape" => MatrixTape K (Fin 2) (Fin 2) (Fin 2) I

structure M2FourBasis (T:M2Tape) where
  G:Finset I
  card:G.card=4
  A:↥G→Mat2 K
  li:LinearIndependent K A
  eval:∀i j:↥G,T.gamma (A i) j.val=if j=i then 1 else 0

theorem m2_full_W_span_rank (T:M2Tape) (h:T.BrentExact):
    Module.finrank K (activeU T.rotate.rotate Finset.univ)=4:=by
  classical
  let S:=T.rotate.rotate
  have hinj:Function.Injective (alphaRestrict S Finset.univ):=by
    intro X Y he
    apply h.gammaLin_injective
    funext j
    exact congrFun he ⟨j,Finset.mem_univ _⟩
  change Module.finrank K (activeU S Finset.univ)=4
  rw [←alphaRestrict_finrank S Finset.univ,LinearMap.finrank_range_of_inj hinj]
  simp [Module.finrank_matrix]

noncomputable def m2FourBasis (T:M2Tape) (h:T.BrentExact):M2FourBasis T:=by
  classical
  let ex:=M3NoConic.literal_basis_subset (K:=K) T.W Finset.univ
  let G:=Classical.choose ex
  have hG: G⊆Finset.univ:=(Classical.choose_spec ex).1
  have hli:= (Classical.choose_spec ex).2.1
  have hspan:= (Classical.choose_spec ex).2.2
  have hd:=finrank_span_eq_card hli
  change Module.finrank K (labelSpan (K:=K) T.W G)=Fintype.card ↥G at hd
  have hr:=m2_full_W_span_rank T h
  change Module.finrank K (labelSpan (K:=K) T.W Finset.univ)=4 at hr
  rw [hspan,hr,Fintype.card_coe] at hd
  have hcard:G.card=4:=hd.symm
  have hG':G.card=Fintype.card (Fin 2)*Fintype.card (Fin 2):=by simpa using hcard
  have hU:Module.finrank K (activeU T.rotate.rotate G)=G.card:=by
    change Module.finrank K (labelSpan (K:=K) T.W G)=G.card
    rw [hspan,hr,hcard]
  let C:=alphaDualBasis T.rotate.rotate G hG' hU
  refine ⟨G,hcard,C,C.linearIndependent,?_⟩
  intro i j
  exact alphaDualBasis_eval T.rotate.rotate G hG' hU i j

namespace M2FourBasis
variable {T:MatrixTape K (Fin 2) (Fin 2) (Fin 2) I}
variable (B:M2FourBasis T)

def extras:Finset I:=Finset.univ\B.G

theorem extras_card (hI:Fintype.card I=6):B.extras.card=2:=by
  classical
  rw [extras,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,hI,B.card]

theorem old_value_self (i:↥(B.G)):T.gamma (B.A i) i.val=1:=by simp [B.eval]
theorem old_value_other (i:↥(B.G)) (j:I) (hj:j∈B.G) (hne:j≠i.val):T.gamma (B.A i) j=0:=by
  have hh:=B.eval i ⟨j,hj⟩
  rwa [if_neg (fun he=>hne (congrArg Subtype.val he))] at hh

theorem old_test_support (i:↥(B.G)):∀j∉insert i.val B.extras,T.gamma (B.A i) j=0:=by
  intro j hj
  have hn:j≠i.val:=by intro he;rw [he] at hj;exact hj (Finset.mem_insert_self _ _)
  have hjG:j∈B.G:=by
    by_contra hnG
    exact hj (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnG⟩))
  exact B.old_value_other i j hjG hn

theorem old_test_det_zero (h:T.BrentExact) (hI:Fintype.card I=6) (i:↥(B.G)):(B.A i).det=0:=by
  apply m2_support_det_zero h _ (insert i.val B.extras) (B.old_test_support i)
  have hc:=Finset.card_insert_le i.val B.extras
  rw [B.extras_card hI] at hc
  omega

theorem old_test_hits_extra (h:T.BrentExact) (i:↥(B.G)):∃k∈B.extras,T.gamma (B.A i) k≠0:=by
  classical
  by_contra! hz
  have hs:∀j∉({i.val}:Finset I),T.gamma (B.A i) j=0:=by
    intro j hj
    by_cases hjG:j∈B.G
    · exact B.old_value_other i j hjG (by simpa using hj)
    · exact hz j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hjG⟩)
  exact (by have hm:=m2_support_nonzero h (B.A i) (B.li.ne_zero i) {i.val} hs;simp at hm)

/-- Replace a basis coefficient with a complementary coefficient.
The dual selector is explicitly adjusted so the replaced label and
that complementary label have no simultaneous response. -/
theorem swapped_test_support (i j:↥(B.G)) (hij:i≠j) (k:I) (hk:k∈B.extras)
    (hc:T.gamma (B.A j) k≠0):
    ∀l∉(insert i.val (insert j.val (B.extras.erase k))),
      T.gamma (B.A i-(T.gamma (B.A i) k/T.gamma (B.A j) k) • B.A j) l=0:=by
  classical
  intro l hl
  let t:=T.gamma (B.A i) k/T.gamma (B.A j) k
  have he:T.gamma (B.A i-t • B.A j) l=T.gamma (B.A i) l-t*T.gamma (B.A j) l:=by
    exact congrFun (by simp only [map_sub,map_smul] : T.gammaLin (B.A i-t • B.A j)=T.gammaLin (B.A i)-t • T.gammaLin (B.A j)) l
  change T.gamma (B.A i-t • B.A j) l=0
  rw [he]
  by_cases hlk:l=k
  · subst l
    dsimp [t]
    field_simp [hc] <;>ring
  · have hs:l∉B.extras:=by
      intro hm
      exact hl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hlk,hm⟩)))
    have hlG:l∈B.G:=by
      by_contra hn
      exact hs (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    have hli:l≠i.val:=by intro he;rw [he] at hl;exact hl (Finset.mem_insert_self _ _)
    have hlj:l≠j.val:=by intro he;rw [he] at hl;exact hl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [B.old_value_other i l hlG hli,B.old_value_other j l hlG hlj,mul_zero,sub_zero]

theorem swapped_test_det_zero (h:T.BrentExact) (hI:Fintype.card I=6) (i j:↥(B.G)) (hij:i≠j)
    (k:I) (hk:k∈B.extras) (hc:T.gamma (B.A j) k≠0):
    (B.A i-(T.gamma (B.A i) k/T.gamma (B.A j) k) • B.A j).det=0:=by
  apply m2_support_det_zero h _ (insert i.val (insert j.val (B.extras.erase k))) (B.swapped_test_support i j hij k hk hc)
  have h1:=Finset.card_insert_le i.val (insert j.val (B.extras.erase k))
  have h2:=Finset.card_insert_le j.val (B.extras.erase k)
  rw [Finset.card_erase_of_mem hk,B.extras_card hI] at h2
  omega

end M2FourBasis
#print axioms m2FourBasis
#print axioms M2FourBasis.old_test_det_zero
#print axioms M2FourBasis.old_test_hits_extra
#print axioms M2FourBasis.swapped_test_det_zero
end M3TwoTriangle
