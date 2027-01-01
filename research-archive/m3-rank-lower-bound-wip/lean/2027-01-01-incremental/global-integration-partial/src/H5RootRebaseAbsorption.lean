import H5DisjointGroupFullRebase
import H5RootOrdinarySubtotal

/-! Simultaneous disjoint common-V rebases make the ordinary aggregates
literal. The rank-one native tests have only the representatives as
ordinary nonzero coordinates. All exterior labels keep their V and W,
so the passive-root absorption inequality applies to the actual tape. -/
noncomputable section
namespace M3Integration
open Classical Module M3Foundation M3Native M3Conductor M3Atoms
open scoped Matrix BigOperators
variable {F I J:Type*} [Field F] [IsAlgClosed F] [Fintype I] [DecidableEq I] [DecidableEq J]

def gammaWForm (C:MatThree F):MatThree F→ₗ[F]F where
  toFun W:=∑p:Fin 3,∑s:Fin 3,C p s*W s p
  map_add' X Y:=by simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c X:=by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro s hs
    change C p s*(c*X s p)=c*(C p s*X s p)
    ring

theorem gammaWForm_tape (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I)
    (C:MatThree F) (i:I):gammaWForm C (T.W i)=T.gamma C i:=rfl

theorem root_commonV_rebase_large_intersection
    (T:MatrixTape F (Fin 3) (Fin 3) (Fin 3) I) (h:T.BrentExact) (hi:Fintype.card I≤21)
    (S:Finset J) (G:J→Finset I) (rep:J→I)
    (hRep:∀j∈S,rep j∈G j)
    (hDisj:∀j∈S,∀k∈S,j≠k→Disjoint (G j) (G k))
    (c d:J→I→F) (hc:∀j∈S,c j (rep j)≠0)
    (hd:∀j∈S,∀i∈G j,T.V i=d j i • T.V (rep j))
    (a s:Fin 3→F) (z:J→F) (hz:∀j∈S,z j≠0)
    (hGamma:∀j∈S,∀i∈G j,T.gamma (Matrix.vecMulVec a s) i=c j i*z j)
    (hOutside:∀i,(∀j∈S,i∉G j)→T.gamma (Matrix.vecMulVec a s) i≠0→T.V i∈(rootRowBankLin s).range)
    (hCase:((S.image rep).card=5∧4≤Module.finrank F (labelSpan (K:=F) T.V (S.image rep)))∨
      (6≤(S.image rep).card∧(S.image rep).card≤8∧5≤Module.finrank F (labelSpan (K:=F) T.V (S.image rep)))):
    2≤Module.finrank F (labelSpan (K:=F) T.V (S.image rep)⊓(rootRowBankLin s).range:Submodule F (MatThree F)) := by
  obtain ⟨T',h',hV,hU,hUout,hW,hWout⟩:=commonV_disjoint_aggregate_rebase_full T h S G rep hRep hDisj c hc d hd
  let C:=Matrix.vecMulVec a s
  let L:=S.image rep
  have hRe(j:J)(hj:j∈S):T'.gamma C (rep j)=z j:=by
    have he:=hW j hj (rep j) (hRep j hj)
    rw [if_pos rfl] at he
    rw [←gammaWForm_tape,he,map_smul,gammaWForm_tape,hGamma j hj (rep j) (hRep j hj),smul_eq_mul]
    field_simp [hc j hj]
  have hOther(i:I)(hi:i∉L)(j:J)(hj:j∈S)(hGi:i∈G j):T'.gamma C i=0:=by
    have hne:i≠rep j:=fun he=>hi (Finset.mem_image.mpr ⟨j,hj,he.symm⟩)
    have he:=hW j hj i hGi
    rw [if_neg hne] at he
    rw [←gammaWForm_tape,he,map_sub,map_smul,gammaWForm_tape,gammaWForm_tape,hGamma j hj i hGi,
      hGamma j hj (rep j) (hRep j hj),smul_eq_mul]
    field_simp [hc j hj] <;> ring
  have hA(i:I)(hi:i∈L):T'.gamma C i≠0:=by
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
    rw [hRe j hj]
    exact hz j hj
  have hExt(i:I)(hi:i∉L)(hne:T'.gamma C i≠0):T'.V i∈(rootRowBankLin s).range:=by
    have hOut(j:J)(hj:j∈S):i∉G j:=fun hGi=>hne (hOther i hi j hj hGi)
    rw [←gammaWForm_tape,hWout i hOut,gammaWForm_tape] at hne
    rw [hV]
    exact hOutside i hOut hne
  have hCase':(L.card=5∧4≤Module.finrank F (labelSpan (K:=F) T'.V L))∨
      (6≤L.card∧L.card≤8∧5≤Module.finrank F (labelSpan (K:=F) T'.V L)):=by rw [hV]; exact hCase
  have hLarge:=root_ordinary_large_intersection h' hi a s L hA hExt hCase'
  rwa [hV] at hLarge

set_option pp.fullNames true
#print axioms gammaWForm_tape
#print axioms root_commonV_rebase_large_intersection
end M3Integration
