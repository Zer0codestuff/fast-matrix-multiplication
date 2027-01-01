import VandermondeMoments
import FiniteConductorGroups
import DyadGauge

/-! Native seven-moment group release: all-low affine conic support
with at most seven distinct evaluation nodes forces an actual atom.
The five native coefficient words are explicit hypotheses, not a
claim that an arbitrary five-dimensional conductor has this form. -/
open scoped Matrix BigOperators
namespace M3Integration
open M3Foundation M3Native M3Atoms M3SharpPlane
variable {K Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]
variable {n:Nat}

def affineQuad (t:K) : Fin 3→K := fun p=>t^p.val

def nativeRowSpaceMap (K S Q:Type*) [Field K] [Fintype S] [Fintype Q] :
    (S→K)→ₗ[K](Matrix S Q K→Q→K) where
  toFun s B q:=∑ z,s z*B z q
  map_add' s r:=by funext B q; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c r:=by
    funext B q
    change ∑ z,(c*r z)*B z q=c*∑ z,r z*B z q
    simp [Finset.mul_sum,mul_assoc]

def groupInnerMap (T:MatrixTape K (Fin 3) Q S I)
    (g:I→Fin n) (w:I→K) (b:I→Q→K) (j:Fin n) :
    Matrix S Q K→Q→K :=
  fun B q=>∑ i,if g i=j then T.beta B i*w i*b i q else 0

def conicWord (g:I→Fin n) (w:I→K) (t:Fin n→K) (k:Fin 5) : I→K :=
  fun i=>w i*t (g i)^k.val

theorem mapCols_outer_general
    (L:(Fin 3→K)→ₗ[K](Fin 3→K)) (a:Fin 3→K) (b:Q→K) :
    mapCols L (Matrix.vecMulVec a b)=Matrix.vecMulVec (L a) b := by
  ext p q
  change L (fun j=>a j*b q) p=L a p*b q
  have he:(fun j=>a j*b q)=b q • a := by
    funext j
    simp [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he,map_smul]
  simp [Pi.smul_apply,smul_eq_mul,mul_comm]

theorem conic_group_moment_mem
    (T:MatrixTape K (Fin 3) Q S I) (hT:T.BrentExact)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Q→K)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hword:∀ k:Fin 5,∃ C:Matrix (Fin 3) S K,T.gamma C=conicWord g w t k)
    (k:Fin 5) (p:Fin 3) :
    (∑ j:Fin n,t j^(k.val+p.val) • groupInnerMap T g w b j)∈
      (nativeRowSpaceMap K S Q).range := by
  classical
  obtain ⟨C,hC⟩:=hword k
  refine ⟨fun s=>(mapCols A.symm.toLinearMap C) p s,?_⟩
  funext B q
  have hnative:=nativeCB_mapCols C (T.gamma C) (nativeCB_gamma T hT C) A.symm.toLinearMap B
  have hh:=congrFun (congrFun hnative p) q
  rw [hC] at hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,conicWord] at hh
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ s,(mapCols A.symm.toLinearMap C) p s*B s q)=
    ∑ j:Fin n,t j^(k.val+p.val)*∑ i,if g i=j then T.beta B i*w i*b i q else 0
  rw [←hh]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hw:w i=0
  · simp [hw]
  · rw [hU i hw,mapCols_outer_general,LinearEquiv.coe_coe,A.symm_apply_apply]
    simp only [Matrix.vecMulVec_apply,affineQuad,mul_ite,mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ,if_true,pow_add]
    ring

theorem small_allLow_conic_atom
    (T:MatrixTape K (Fin 3) Q S I) (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (g:I→Fin n) (w:I→K) (t:Fin n→K) (b:I→Q→K)
    (A:(Fin 3→K)≃ₗ[K](Fin 3→K))
    (ht:Function.Injective t) (hn:1≤n) (hn7:n≤7)
    (hact:∀ j:Fin n,∃ i:I,g i=j ∧ w i≠0)
    (hU:∀ i,w i≠0→T.U i=Matrix.vecMulVec (A (affineQuad (t (g i)))) (b i))
    (hword:∀ k:Fin 5,∃ C:Matrix (Fin 3) S K,T.gamma C=conicWord g w t k) :
    ∃ G:Finset I,CAtom T G := by
  classical
  let L:Submodule K (Matrix S Q K→Q→K):=(nativeRowSpaceMap K S Q).range
  have hM (e:Fin n):(∑ j:Fin n,t j^e.val • groupInnerMap T g w b j)∈L := by
    let k:Fin 5:=⟨min e.val 4,by omega⟩
    let p:Fin 3:=⟨e.val-min e.val 4,by have he:=e.isLt;omega⟩
    have he:k.val+p.val=e.val := by simp [k,p]
    simpa only [he] using conic_group_moment_mem T hm.1 g w t b A hU hword k p
  have hgroup:=vector_moments_in_submodule t ht (groupInnerMap T g w b) L hM
  let j:Fin n:=⟨0,by omega⟩
  obtain ⟨r,hr⟩:=hgroup j
  let a:=A (affineQuad (t j))
  let C:=Matrix.vecMulVec a r
  let c:I→K:=fun i=>if g i=j then w i else 0
  let G:Finset I:=Finset.univ.filter (fun i=>g i=j ∧ w i≠0)
  have hc:nativeCB T C c := by
    intro B
    ext p q
    have hh:=congrFun (congrFun hr B) q
    change (∑ s,r s*B s q)=(∑ i,if g i=j then T.beta B i*w i*b i q else 0) at hh
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,C,Matrix.vecMulVec_apply]
    have hR : (∑ s,a p*r s*B s q)=a p*(∑ s,r s*B s q) := by
      simp only [Finset.mul_sum]
      congr 1
      funext s
      ring
    rw [hR,hh,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hgj:g i=j
    · by_cases hw:w i=0
      · simp [c,hgj,hw]
      · rw [hU i hw]
        simp only [c,hgj,if_true,Matrix.vecMulVec_apply]
        simp only [a]
        ring
    · simp [c,hgj]
  have ha:a≠0:=by
    intro he
    have h0:affineQuad (t j)=0:=A.injective (he.trans (map_zero A).symm)
    have h:=congrFun h0 0
    simpa [affineQuad] using h
  have hG (i:I) (hi:i∈G):T.U i∈pointBank a := by
    have hi':g i=j ∧ w i≠0:=(Finset.mem_filter.mp hi).2
    rw [hU i hi'.2,hi'.1]
    intro q
    refine Submodule.mem_span_singleton.mpr ⟨b i q,?_⟩
    funext p
    simp [a,Matrix.vecMulVec_apply,mul_comm]
  have hsup (i:I) (hi:c i≠0):i∈G := by
    simp only [G,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases hg:g i=j
    · exact ⟨hg,by simpa [c,hg] using hi⟩
    · exact False.elim (hi (by simp [c,hg]))
  obtain ⟨i,hi,hwi⟩:=hact j
  exact single_low_group_atom hm hq hpoint C c hc a ha G hG hsup ⟨i,by simpa [c,hi] using hwi⟩

#print axioms conic_group_moment_mem
#print axioms small_allLow_conic_atom
end M3Integration
