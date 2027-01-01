import RegularDyadTwo
/-! Projecting the right factor of a dyad bank of full left rank
cannot produce a smallest-dimensional bank without making its
literal right directions separate into fixed groups. This elementary
coordinate argument applies to the three-dimensional H restriction,
without classifying a matrix pencil. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native
variable {K P R S I J:Type*} [Field K] [Fintype P] [Fintype R] [Fintype S] [Fintype I] [Fintype J] [DecidableEq J]

def selectorDyadMap (a:J→P→K) (b:J→R→K):(J→K)→ₗ[K]Matrix P R K where
  toFun c:=∑ j,c j•Matrix.vecMulVec (a j) (b j)
  map_add' c d:=by simp [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t c:=by simp [Pi.smul_apply,smul_eq_mul,smul_smul,Finset.smul_sum]

theorem selectorDyadMap_injective (a:J→P→K) (b:J→R→K) (p:J→P→K)
    (hp:∀ j k,dotProduct (p j) (a k)=if j=k then 1 else 0)
    (hb:∀ j,b j≠0):Function.Injective (selectorDyadMap a b):=by
  intro c d hcd
  funext j
  have hh:=congrArg (Matrix.vecMul (p j)) hcd
  change Matrix.vecMul (p j) (∑ k,c k•Matrix.vecMulVec (a k) (b k))=
    Matrix.vecMul (p j) (∑ k,d k•Matrix.vecMulVec (a k) (b k)) at hh
  simp only [Matrix.vecMul_sum,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,hp,ite_smul,one_smul,zero_smul,smul_zero] at hh
  have hh':c j•b j=d j•b j:=by simpa using hh
  have hz:(c j-d j)•b j=0:=by rw [sub_smul,hh',sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right (hb j))

theorem selectorDyadMap_range (a:I→P→K) (b:I→R→K) (e:J→I) (p:J→P→K)
    (hp:∀ j k,dotProduct (p j) (a (e k))=if j=k then 1 else 0)
    (hb:∀ j,b (e j)≠0) (hRank:Module.finrank K (dyadTwoBank a b)≤Fintype.card J):
    (selectorDyadMap (a∘e) (b∘e)).range=dyadTwoBank a b:=by
  have hi:=selectorDyadMap_injective (a∘e) (b∘e) p hp hb
  have hdim:Module.finrank K (selectorDyadMap (a∘e) (b∘e)).range=Fintype.card J:=by
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card]
  have hle:(selectorDyadMap (a∘e) (b∘e)).range≤dyadTwoBank a b:=by
    rintro _ ⟨c,rfl⟩
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e j,rfl⟩)
  exact Submodule.eq_of_le_of_finrank_le hle (by omega)

theorem selectorDyadMap_right_coordinates (a:I→P→K) (b:I→R→K) (e:J→I) (p:J→P→K)
    (hp:∀ j k,dotProduct (p j) (a (e k))=if j=k then 1 else 0)
    (hb:∀ j,b (e j)≠0) (hRank:Module.finrank K (dyadTwoBank a b)≤Fintype.card J)
    (i:I) (j:J) (hij:dotProduct (p j) (a i)≠0):b i∈K∙b (e j):=by
  have hEq:=selectorDyadMap_range a b e p hp hb hRank
  have hm:Matrix.vecMulVec (a i) (b i)∈(selectorDyadMap (a∘e) (b∘e)).range:=hEq.symm ▸ Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩:=hm
  have hh:=congrArg (Matrix.vecMul (p j)) hc
  change Matrix.vecMul (p j) (∑ k,c k•Matrix.vecMulVec (a (e k)) (b (e k)))=
    Matrix.vecMul (p j) (Matrix.vecMulVec (a i) (b i)) at hh
  simp only [Matrix.vecMul_sum,Matrix.vecMul_smul,Matrix.vecMul_vecMulVec,hp,ite_smul,one_smul,zero_smul,smul_zero] at hh
  have hh':c j•b (e j)=dotProduct (p j) (a i)•b i:=by simpa using hh
  refine Submodule.mem_span_singleton.mpr ⟨(dotProduct (p j) (a i))⁻¹*c j,?_⟩
  rw [mul_smul,hh',←mul_smul,inv_mul_cancel₀ hij,one_smul]

theorem literal_dyad_bank_of_independent_left (a:I→P→K) (v:I→S→K) (F:(S→K)→ₗ[K](R→K))
    (e:J→I) (p:J→P→K) (hp:∀ j k,dotProduct (p j) (a (e k))=if j=k then 1 else 0)
    (ha:∀ i,a i=∑ j,dotProduct (p j) (a i)•a (e j))
    (hb:∀ j,F (v (e j))≠0)
    (hRank:Module.finrank K (dyadTwoBank a (fun i=>F (v i)))≤Fintype.card J)
    (hLift:∀ i j,F (v i)∈K∙F (v (e j))→v i∈K∙v (e j)):
    (selectorDyadMap (a∘e) (v∘e)).range=dyadTwoBank a v:=by
  classical
  apply le_antisymm
  · rintro _ ⟨c,rfl⟩
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he:∀ j: J,∃ t:K,dotProduct (p j) (a i)•v i=t•v (e j):=by
      intro j
      by_cases hz:dotProduct (p j) (a i)=0
      · exact ⟨0,by simp [hz]⟩
      · obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hLift i j (selectorDyadMap_right_coordinates a (fun i=>F (v i)) e p hp hb hRank i j hz))
        exact ⟨dotProduct (p j) (a i)*c,by rw [mul_smul,hc]⟩
    choose c hc using he
    refine ⟨c,?_⟩
    ext p' r
    simp only [selectorDyadMap,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    rw [congrFun (ha i) p',Finset.sum_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hh:=congrFun (hc j) r
    change dotProduct (p j) (a i)*v i r=c j*v (e j) r at hh
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    calc
      c j*(a (e j) p'*v (e j) r)=a (e j) p'*(c j*v (e j) r):=by ring
      _=a (e j) p'*(dotProduct (p j) (a i)*v i r):=by rw [hh]
      _=(dotProduct (p j) (a i)*a (e j) p')*v i r:=by ring

#print axioms selectorDyadMap_injective
#print axioms selectorDyadMap_range
#print axioms selectorDyadMap_right_coordinates
#print axioms literal_dyad_bank_of_independent_left
end M3Atoms
