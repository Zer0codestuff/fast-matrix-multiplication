import HinvSegreFactor
import HinvDetDistinctTerminal

/-! A rank-two kernel map cannot be constant along a ruling
through a sextic point whose specified kernel determines the
normal uniquely. This is the only ruling-variation premise in
the smooth quadric degree obstruction. -/
noncomputable section
namespace M3Integration
open Classical MvPolynomial Module
open scoped Matrix BigOperators
variable {F:Type*} [Field F] [IsAlgClosed F]

def SexticUniqueKernelData {n:Nat} (M:(Fin n→F)→ₗ[F]MatThree F)
    (k:Fin n→MvPolynomial (Fin 2) F):Prop :=
  ∀ x:Fin 2→F,x≠0→∀y:Fin n→F,
    (M y).mulVec (fun i=>eval x (binaryVeronese i))=0→
    y∈F∙(fun j=>eval x (k j))

theorem binary_outside_line (v:Fin 2→F) (hv:v≠0):
    ∃w:Fin 2→F,w∉F∙v := by
  by_contra hn
  push Not at hn
  have he:F∙v=⊤:=top_unique (fun w _=>hn w)
  have hh:Module.finrank F (F∙v:Submodule F (Fin 2→F))=1:=finrank_span_singleton hv
  rw [he,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  omega

theorem segre_kernel_variation
    (M:(Fin 4→F)→ₗ[F]MatThree F)
    (k:Fin 4→MvPolynomial (Fin 2) F) (hK:SexticKernelData M k)
    (hUnique:SexticUniqueKernelData M k)
    (a b:Fin 2→MvPolynomial (Fin 2) F)
    (hA:BinaryBasepointFree a) (hB:BinaryBasepointFree b)
    (hEq:k=segreCoords a b)
    (u:Fin 3→MvPolynomial (Fin 4) F)
    (hU:∀p q:Fin 2→F,p≠0→q≠0→
      let U:Fin 3→F:=fun j=>eval (segreJoin p q) (u j)
      U≠0∧(M (segreCoords p q)).mulVec U=0):
    (∃ p p' q:Fin 2→F,∃ i,eval (segreJoin p q) (u i)≠eval (segreJoin p' q) (u i))∧
    (∃ p q q':Fin 2→F,∃ i,eval (segreJoin p q) (u i)≠eval (segreJoin p q') (u i)) := by
  let x:Fin 2→F:=![1,0]
  have hx:x≠0:=by intro hz;have he:=congrFun hz 0;simp [x] at he
  let p:=fun j=>eval x (a j)
  let q:=fun j=>eval x (b j)
  have hp:p≠0:=by obtain ⟨i,hi⟩:=hA x hx;intro hz;exact hi (congrFun hz i)
  have hq:q≠0:=by obtain ⟨i,hi⟩:=hB x hx;intro hz;exact hi (congrFun hz i)
  have hpq:segreCoords p q=(fun j=>eval x (k j)):=by
    rw [hEq]
    funext j
    fin_cases j <;> simp [segreCoords,p,q,map_mul]
  let w:Fin 3→F:=fun i=>eval x (binaryVeronese i)
  have hw:w≠0:=by obtain ⟨i,hi⟩:=binaryVeronese_basepointFree x hx;intro hz;exact hi (congrFun hz i)
  let U:Fin 3→F:=fun j=>eval (segreJoin p q) (u j)
  have hU0:=hU p q hp hq
  have hker:U∈(M (segreCoords p q)).mulVecLin.ker:=LinearMap.mem_ker.mpr hU0.2
  rw [hpq,adjugate_nonzero_kernel_line _ (hK x hx).1 w hw (hK x hx).2.2] at hker
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hker
  have hc0:c≠0:=by intro hz;exact hU0.1 (by simpa [hz] using hc.symm)
  have hTransfer(y:Fin 4→F)(hy:(M y).mulVec U=0):y∈F∙segreCoords p q:=by
    rw [hpq]
    apply hUnique x hx y
    rw [←hc,Matrix.mulVec_smul] at hy
    exact (smul_eq_zero.mp hy).resolve_left hc0
  constructor
  · obtain ⟨p',hp'⟩:=binary_outside_line p hp
    have hp'0:p'≠0:=by intro hz;apply hp';rw [hz];exact Submodule.zero_mem _
    by_contra hn
    push Not at hn
    have hsame:(fun i=>eval (segreJoin p' q) (u i))=U:=by
      funext i
      exact (hn p p' q i).symm
    have hN:=hU p' q hp'0 hq
    have hy:(M (segreCoords p' q)).mulVec U=0:=by rw [←hsame];exact hN.2
    exact hp' (segreCoords_left_line_reflect p p' q hq (hTransfer _ hy))
  · obtain ⟨q',hq'⟩:=binary_outside_line q hq
    have hq'0:q'≠0:=by intro hz;apply hq';rw [hz];exact Submodule.zero_mem _
    by_contra hn
    push Not at hn
    have hsame:(fun i=>eval (segreJoin p q') (u i))=U:=by
      funext i
      exact (hn p q q' i).symm
    have hN:=hU p q' hp hq'0
    have hy:(M (segreCoords p q')).mulVec U=0:=by rw [←hsame];exact hN.2
    exact hq' (segreCoords_right_line_reflect p q q' hp (hTransfer _ hy))

set_option pp.fullNames true
#print axioms binary_outside_line
#print axioms segre_kernel_variation
end M3Integration
