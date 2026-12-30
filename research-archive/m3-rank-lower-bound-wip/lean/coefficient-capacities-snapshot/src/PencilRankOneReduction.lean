import PencilBlockMask
import PencilCoordinates
import RankOneCommPencilDiagonal
/-! Reduction from an arbitrary semisimple rank-one-commutator pencil
to F's audited diagonal crossing lemma. No characteristic restriction. -/
open scoped BigOperators Matrix
namespace M3Native
attribute [local instance] Classical.propDecidable
variable {K J : Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

theorem eigBlockProjection_eigen (a:J→K) (x:J→K) (lam c:K)
    (hx : (Matrix.diagonal a).mulVec x=lam • x) :
    (eigBlockProjection a c).mulVec x=if lam=c then x else 0 := by
  classical
  funext i
  have he := congrFun hx i
  rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he
  have hzero : a i≠lam→x i=0 := by
    intro hn
    by_contra hz
    exact hn (mul_right_cancel₀ hz he)
  rw [eigBlockProjection,Matrix.mulVec_diagonal]
  by_cases h : lam=c
  · rw [if_pos h]
    by_cases hi:a i=c
    · simp [hi]
    · have h' : a i≠lam:=by simpa [h] using hi
      simp [hi,hzero h']
  · rw [if_neg h]
    by_cases hi:a i=c
    · have h' : a i≠lam:=by rw [hi]; exact Ne.symm h
      simp [hi,hzero h']
    · simp [hi]

theorem eigBlockProjection_B_eq (a:J→K) (B:Matrix J J K) (x:J→K) (lam:K)
    (hx : (Matrix.diagonal a).mulVec x=lam • x) :
    (eigBlockProjection a lam).mulVec (B.mulVec x)=(eigBlockPart a B).mulVec x := by
  classical
  funext i
  have hzero (j:J) : a j≠lam→x j=0 := by
    intro hn
    have he := congrFun hx j
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at he
    by_contra hz
    exact hn (mul_right_cancel₀ hz he)
  rw [eigBlockProjection,Matrix.mulVec_diagonal]
  change (if a i=lam then (1:K) else 0)*(∑ j,B i j*x j)=
    ∑ j,eigBlockPart a B i j*x j
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eigBlockPart_apply]
  by_cases hn:a j=lam
  · rw [hn]
    by_cases hi:a i=lam <;> simp [hi]
  · simp [hzero j hn]

theorem matrix_mulVecLin_sub (A B:Matrix J J K) :
    (A-B).mulVecLin=A.mulVecLin-B.mulVecLin := by
  apply LinearMap.ext
  intro x
  exact Matrix.sub_mulVec _ _ _

theorem matrix_mulVecLin_smul (c:K) (A:Matrix J J K) :
    (c • A).mulVecLin=c • A.mulVecLin := by
  apply LinearMap.ext
  intro x
  exact Matrix.smul_mulVec _ _ _

section BasisTransport
variable {V : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]

theorem basis_matrix_commute_iff (b:Module.Basis J K V) (A B:Module.End K V) :
    Commute (LinearMap.toMatrix b b A) (LinearMap.toMatrix b b B)↔Commute A B := by
  constructor
  · intro h
    change A.comp B=B.comp A
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b A B,LinearMap.toMatrix_comp b b b B A]
    exact h.eq
  · intro h
    change LinearMap.toMatrix b b A*LinearMap.toMatrix b b B=
      LinearMap.toMatrix b b B*LinearMap.toMatrix b b A
    rw [← LinearMap.toMatrix_comp b b b A B,← LinearMap.toMatrix_comp b b b B A]
    exact congrArg (LinearMap.toMatrix b b) h.eq

theorem basis_matrix_affine_no_defect (b:Module.Basis J K V) (A B:Module.End K V)
    (h:∀ c d:K,(B+c • A-d • 1).ker⊓(B+c • A-d • 1).range=(⊥ : Submodule K V)) :
    ∀ c d:K,
      (LinearMap.toMatrix b b B+c • LinearMap.toMatrix b b A-d • (1:Matrix J J K)).mulVecLin.ker⊓
      (LinearMap.toMatrix b b B+c • LinearMap.toMatrix b b A-d • (1:Matrix J J K)).mulVecLin.range=⊥ := by
  intro c d
  have he:=basis_matrix_no_defect b (B+c • A-d • 1) (h c d)
  simpa only [map_sub,map_add,map_smul,LinearMap.toMatrix_one] using he

theorem matrix_affine_no_defect_toLin (A B:Matrix J J K)
    (h:∀ c d:K,(B+c • A-d • (1:Matrix J J K)).mulVecLin.ker⊓
      (B+c • A-d • (1:Matrix J J K)).mulVecLin.range=⊥) :
    ∀ c d:K,(B.mulVecLin+c • A.mulVecLin-d • 1).ker⊓
      (B.mulVecLin+c • A.mulVecLin-d • 1).range=⊥ := by
  intro c d
  have hh:=h c d
  simpa only [matrix_mulVecLin_sub,Matrix.mulVecLin_add,matrix_mulVecLin_smul,Matrix.mulVecLin_one,Module.End.one_eq_id] using hh

theorem diagonal_rankOneComm_pencil (a:J→K) (B:Matrix J J K)
    (hA:∀ d:K,((Matrix.diagonal a).mulVecLin-d • 1).ker⊓
      ((Matrix.diagonal a).mulVecLin-d • 1).range=(⊥ : Submodule K (J→K)))
    (hB:∀ c d:K,(B+c • Matrix.diagonal a-d • (1:Matrix J J K)).mulVecLin.ker⊓
      (B+c • Matrix.diagonal a-d • (1:Matrix J J K)).mulVecLin.range=⊥)
    (hcomm:((Matrix.diagonal a)*B-B*(Matrix.diagonal a)).rank≤1) :
    Commute (Matrix.diagonal a) B := by
  classical
  let A:=(Matrix.diagonal a).mulVecLin
  let C:=(eigBlockPart a B).mulVecLin
  let N:=B.mulVecLin
  have hC : ∀ d:K,(C-d • 1).ker⊓(C-d • 1).range=⊥ := by
    intro d
    apply eigBlockPart_no_defect a B hcomm
    intro d'
    have hh:=matrix_affine_no_defect_toLin (Matrix.diagonal a) B hB 0 d'
    simpa using hh
  have hAC:Commute A C:=by
    change A.comp C=C.comp A
    rw [show A=(Matrix.diagonal a).mulVecLin from rfl,show C=(eigBlockPart a B).mulVecLin from rfl,
      ← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin (eigBlockPart_comm a B).eq
  obtain ⟨b,la,mu,hla,hmu⟩:=simultaneous_pair_eigenbasis_of_no_defect A C hAC hA hC
  let b' := LinearMap.toMatrix b b N
  have hdiag:=eigenbasis_matrix_diagonal b A la hla
  have hNdef := matrix_affine_no_defect_toLin (Matrix.diagonal a) B hB
  have hno := basis_matrix_affine_no_defect b A N hNdef
  rw [hdiag] at hno
  have hcr : (Matrix.diagonal la*b'-b'*Matrix.diagonal la).rank≤1 := by
    rw [show b'=LinearMap.toMatrix b b N from rfl,← hdiag,basis_matrix_comm_rank]
    change Module.finrank K ((Matrix.diagonal a).mulVecLin.comp B.mulVecLin-
      B.mulVecLin.comp (Matrix.diagonal a).mulVecLin).range≤1
    rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,← matrix_mulVecLin_sub,
      Matrix.finrank_range_mulVecLin]
    exact hcomm
  have hproj (c:K) : LinearMap.toMatrix b b (eigBlockProjection a c).mulVecLin=
      Matrix.diagonal (fun i=>if la i=c then 1 else 0) := by
    apply eigenbasis_matrix_diagonal
    intro i
    have he:=eigBlockProjection_eigen a (b i) (la i) c (hla i)
    by_cases hi:la i=c <;> simpa [hi] using he
  have hblock (i j:Fin (Module.finrank K (J→K))) (hij:i≠j) (he:la i=la j) :
      b' i j=0 := by
    have hB := eigBlockProjection_B_eq a B (b j) (la j) (hla j)
    change (eigBlockProjection a (la j)).mulVecLin (N (b j))=C (b j) at hB
    rw [hmu] at hB
    have hh := congrFun (basis_matrix_coord b (eigBlockProjection a (la j)).mulVecLin (N (b j))) i
    rw [hproj,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,if_pos he,hB,map_smul,Pi.smul_apply,
      Module.Basis.equivFun_self,if_neg (Ne.symm hij),smul_zero,one_mul] at hh
    change LinearMap.toMatrix b b N i j=0
    rw [LinearMap.toMatrix_apply]
    exact hh
  have hc := M3Atoms.diagonal_rank_one_comm_pencil_commute la b' hblock hcr hno
  have hc' : Commute A N := (basis_matrix_commute_iff b A N).mp (by rwa [hdiag])
  change Matrix.diagonal a*B=B*Matrix.diagonal a
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul]
  exact hc'.eq

theorem rankOneComm_pencil_commute (A B : Module.End K V)
    (hA:∀ d:K,(A-d • 1).ker⊓(A-d • 1).range=(⊥ : Submodule K V))
    (hB:∀ c d:K,(B+c • A-d • 1).ker⊓(B+c • A-d • 1).range=(⊥ : Submodule K V))
    (hr:Module.finrank K (A.comp B-B.comp A).range≤1) : Commute A B := by
  classical
  obtain ⟨b,a,ha⟩:=eigenbasis_of_no_defect A hA
  have hdiag:=eigenbasis_matrix_diagonal b A a ha
  have hA' (d:K) : ((Matrix.diagonal a).mulVecLin-d • 1).ker⊓
      ((Matrix.diagonal a).mulVecLin-d • 1).range=⊥ := by
    have he:=basis_matrix_no_defect b (A-d • 1) (hA d)
    rw [map_sub,map_smul,LinearMap.toMatrix_one,hdiag,matrix_mulVecLin_sub,matrix_mulVecLin_smul,
      Matrix.mulVecLin_one] at he
    exact he
  have hB':=basis_matrix_affine_no_defect b A B hB
  rw [hdiag] at hB'
  have hr' : (Matrix.diagonal a*LinearMap.toMatrix b b B-
      LinearMap.toMatrix b b B*Matrix.diagonal a).rank≤1 := by
    rw [← hdiag,basis_matrix_comm_rank]
    exact hr
  apply (basis_matrix_commute_iff b A B).mp
  rw [hdiag]
  exact diagonal_rankOneComm_pencil a (LinearMap.toMatrix b b B) hA' hB' hr'

end BasisTransport

#print axioms rankOneComm_pencil_commute
end M3Native
