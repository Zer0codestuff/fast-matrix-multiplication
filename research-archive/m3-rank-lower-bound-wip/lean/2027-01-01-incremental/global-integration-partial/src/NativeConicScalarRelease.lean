import AffineQuadMDS

import NativeConicGroupSupport
import VandermondeMoments

/-! Native group held-pair identity and scalar group atom release.
Nine scalar moments with at most nine distinct nodes force a
literal group rank-one physical test, not just projected factors. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {n:Nat}

def groupWord (g:I→Fin n) (w:I→K) (j:Fin n):I→K:=fun i=>if g i=j then w i else 0

theorem group_held_cell
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (j:Fin n) (hV:∀ i,w i≠0→g i=j→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (p q r s:Fin 3):
    ∑ i,groupWord g w j i*(T.U i p q*T.V i r s)=
      A (affineQuad (t j)) p*B (affineQuad (t j)) s*groupInnerMatrix g w b c j q r := by
  classical
  simp only [groupInnerMatrix,Matrix.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hg:g i=j
  · by_cases hw:w i=0
    · simp [groupWord,hg,hw]
    · rw [hU _ hw,hV _ hw hg,hg]
      simp only [groupWord,hg,if_true,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
      ring
  · simp [groupWord,hg]

theorem scalar_inner_group_atom_local
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hm:T.IsMinimal) (hpoint:PointCapacity T)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (j:Fin n) (hV:∀ i,w i≠0→g i=j→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (hact:∃ i:I,g i=j ∧ w i≠0) (l:K)
    (hscalar:groupInnerMatrix g w b c j=l • (1:MatThree K)) :
    ∃ G:Finset I,CAtom T G := by
  classical
  let a:=A (affineQuad (t j))
  let r:=B (affineQuad (t j))
  let C:=l • Matrix.vecMulVec a r
  let d:=groupWord g w j
  have hcell(p q q' s:Fin 3):∑ i,d i*(T.U i p q*T.V i q' s)=if q=q' then C p s else 0 := by
    rw [group_held_cell T g w t b c A B hU j hV p q q' s,hscalar]
    by_cases h:q=q'
    · simp [C,a,r,h,Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    · simp [h,Matrix.smul_apply]
  have he: d=T.gamma C := by
    apply funext
    intro j0
    let f:I→K:=d-T.gamma C
    have hz:=hm.held_pair_no_relation f (by
      intro p q q' s
      have h1:=hcell p q q' s
      have h2:=hm.1.slice C p q q' s
      have hh:=sub_eq_zero.mpr (h1.trans h2.symm)
      rw [←Finset.sum_sub_distrib] at hh
      convert hh using 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [f,Pi.sub_apply]
      ring)
    exact sub_eq_zero.mp (hz j0)
  have hc:nativeCB T C d := by rw [he];exact nativeCB_gamma T hm.1 C
  let G:=activeConicGroup g w j
  have ha:a≠0:=affineQuad_nonzero A (t j)
  have hG(i:I)(hi:i∈G):T.U i∈pointBank a := by
    have hi':g i=j ∧ w i≠0:=(Finset.mem_filter.mp hi).2
    rw [hU _ hi'.2,hi'.1]
    intro q
    exact Submodule.mem_span_singleton.mpr ⟨b i q,by funext p;simp [a,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,mul_comm]⟩
  have hsupp(i:I)(hi:d i≠0):i∈G := by
    by_cases hg:g i=j
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,by simpa [d,groupWord,hg] using hi⟩
    · exact False.elim (hi (by simp [d,groupWord,hg]))
  obtain ⟨i,hi,hw⟩:=hact
  exact single_low_group_atom hm (by decide) hpoint C d hc a ha G hG hsupp ⟨i,by simp [d,groupWord,hi,hw]⟩

theorem scalar_inner_group_atom
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hm:T.IsMinimal) (hpoint:PointCapacity T)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (j:Fin n) (hact:∃ i:I,g i=j ∧ w i≠0) (l:K)
    (hscalar:groupInnerMatrix g w b c j=l • (1:MatThree K)) :
    ∃ G:Finset I,CAtom T G :=
  scalar_inner_group_atom_local T hm hpoint g w t b c A B hU j (fun i hi _=>hV i hi) hact l hscalar

theorem nine_or_fewer_matching_groups_atom
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hm:T.IsMinimal) (hpoint:PointCapacity T)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b c:I→Fin 3→K)
    (A B:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hV:∀ i,w i≠0→T.V i=Matrix.vecMulVec (c i) (B (affineQuad (t (g i)))))
    (C:Fin 5→MatThree K) (hC:∀ k,T.gamma (C k)=conicWord g w t k)
    (ht:Function.Injective t) (hn:1≤n) (hn9:n≤9) (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0) :
    ∃ G:Finset I,CAtom T G := by
  obtain ⟨ell,hell⟩:=native_nine_scalar_moments T hm.1 g w t b c A B hU hV C hC
  let M:=groupInnerMatrix g w b c
  let L:Submodule K (MatThree K):=K∙(1:MatThree K)
  have hMom(e:Fin n):∑ j,(t j)^e.val • M j∈L := by
    rw [←show (Fin.castLE hn9 e).val=e.val by rfl]
    rw [hell]
    exact Submodule.smul_mem L _ (Submodule.mem_span_singleton_self _)
  have h:=vector_moments_in_submodule t ht M L hMom
  let j:Fin n:=⟨0,by omega⟩
  obtain ⟨l,hl⟩:=Submodule.mem_span_singleton.mp (h j)
  exact scalar_inner_group_atom T hm hpoint g w t b c A B hU hV j (hact j) l hl.symm

#print axioms scalar_inner_group_atom_local
#print axioms scalar_inner_group_atom
#print axioms nine_or_fewer_matching_groups_atom
end M3Integration
