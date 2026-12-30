import PencilNoDefectEigenbasis
import MMRank.RankOneMinors
/-! Block diagonal part of the second pencil operator. A rank-one
commutator permits crossing arrows only in one direction at each
first-operator eigenspace. The diagonal block operator is consequently
semisimple whenever the original second operator is. -/
open scoped BigOperators Matrix
namespace M3Native
attribute [local instance] Classical.propDecidable
variable {K J : Type*} [Field K] [IsAlgClosed K] [Fintype J] [DecidableEq J]

noncomputable def eigBlockPart (a : J→K) (B : Matrix J J K) : Matrix J J K := by
  classical
  exact Matrix.of fun i j=>if a i=a j then B i j else 0

noncomputable def eigBlockProjection (a : J→K) (c:K) : Matrix J J K := by
  classical
  exact Matrix.diagonal fun i=>if a i=c then 1 else 0

theorem eigBlockPart_apply (a:J→K) (B:Matrix J J K) (i j:J) :
    eigBlockPart a B i j=if a i=a j then B i j else 0 := by
  classical rfl

theorem eigBlockProjection_comm (a:J→K) (B:Matrix J J K) (c:K) :
    Commute (eigBlockProjection a c) (eigBlockPart a B) := by
  classical
  change eigBlockProjection a c*eigBlockPart a B=eigBlockPart a B*eigBlockProjection a c
  ext i j
  simp only [eigBlockProjection,Matrix.diagonal_mul,Matrix.mul_diagonal,eigBlockPart_apply]
  by_cases he:a i=a j
  · rw [he]; ring
  · simp [he]

theorem eigBlockPart_comm (a:J→K) (B:Matrix J J K) :
    Commute (Matrix.diagonal a) (eigBlockPart a B) := by
  classical
  change Matrix.diagonal a*eigBlockPart a B=eigBlockPart a B*Matrix.diagonal a
  ext i j
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal,eigBlockPart_apply]
  by_cases he:a i=a j
  · rw [he]; ring
  · simp [he]

theorem rankOneComm_block_one_way (a:J→K) (B:Matrix J J K)
    (hcomm:((Matrix.diagonal a)*B-B*(Matrix.diagonal a)).rank≤1)
    (c:K) :
    (∀ i j,a i=c→a j≠c→B i j=0) ∨
    (∀ i j,a i≠c→a j=c→B i j=0) := by
  classical
  let M:=Matrix.diagonal a*B-B*Matrix.diagonal a
  have he (i j:J) : M i j=(a i-a j)*B i j := by
    change (Matrix.diagonal a*B) i j-(B*Matrix.diagonal a) i j=_
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    ring
  by_cases hin:∀ i j,a i=c→a j≠c→B i j=0
  · exact Or.inl hin
  · push_neg at hin
    obtain ⟨i,j,hi,hj,hij⟩:=hin
    right
    intro k l hk hl
    have hm:=MMRank.minor_two_eq_zero_of_rank_le_one M hcomm i k j l
    have hil : M i l=0 := by rw [he,hi,hl,sub_self,zero_mul]
    rw [hil,zero_mul,sub_zero] at hm
    have hMij : M i j≠0 := by
      rw [he,hi]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hj)) hij
    have hMkl := (mul_eq_zero.mp hm).resolve_left hMij
    rw [he,hl] at hMkl
    exact (mul_eq_zero.mp hMkl).resolve_left (sub_ne_zero.mpr hk)

theorem eigBlockProjection_incoming (a:J→K) (B:Matrix J J K) (c:K)
    (hin:∀ i j,a i=c→a j≠c→B i j=0) :
    eigBlockProjection a c*B=eigBlockPart a B*eigBlockProjection a c := by
  classical
  ext i j
  simp only [eigBlockProjection,Matrix.diagonal_mul,Matrix.mul_diagonal,eigBlockPart_apply]
  by_cases hi:a i=c <;> by_cases hj:a j=c
  · simp [hi,hj]
  · simp [hi,hj,hin i j hi hj]
  · simp [hi,hj]
  · simp [hi,hj]

theorem eigBlockProjection_outgoing (a:J→K) (B:Matrix J J K) (c:K)
    (hout:∀ i j,a i≠c→a j=c→B i j=0) :
    B*eigBlockProjection a c=eigBlockProjection a c*eigBlockPart a B := by
  classical
  ext i j
  simp only [eigBlockProjection,Matrix.diagonal_mul,Matrix.mul_diagonal,eigBlockPart_apply]
  by_cases hi:a i=c <;> by_cases hj:a j=c
  · simp [hi,hj]
  · simp [hi,hj,Ne.symm hj]
  · simp [hi,hj,hout i j hi hj]
  · simp [hi,hj]

/-- Every indicated coordinate block of the original second operator
has either no incoming crossing or no outgoing crossing. The first
case is a projected eigenvector span, the second is a restriction;
in both cases a range-kernel defect would be inherited. -/
theorem eigBlockPart_no_defect (a:J→K) (B:Matrix J J K)
    (hcomm:((Matrix.diagonal a)*B-B*(Matrix.diagonal a)).rank≤1)
    (hB:∀ d:K,(B.mulVecLin-d • 1).ker⊓(B.mulVecLin-d • 1).range=(⊥ : Submodule K (J→K)))
    (d:K) :
    ((eigBlockPart a B).mulVecLin-d • 1).ker⊓
      ((eigBlockPart a B).mulVecLin-d • 1).range=(⊥ : Submodule K (J→K)) := by
  classical
  let A : Module.End K (J→K):=B.mulVecLin
  let C : Module.End K (J→K):=(eigBlockPart a B).mulVecLin
  let L : Module.End K (J→K):=C-d • 1
  let N : Module.End K (J→K):=A-d • 1
  change L.ker⊓L.range=⊥
  apply eq_bot_iff.mpr
  intro z hz
  obtain ⟨x,hx⟩:=hz.2
  have hLz : L z=0:=LinearMap.mem_ker.mp hz.1
  rw [Submodule.mem_bot]
  funext i
  let p:= (eigBlockProjection a (a i)).mulVecLin
  have hpc : p.comp C=C.comp p := by
    have he:=eigBlockProjection_comm a B (a i)
    change (eigBlockProjection a (a i)).mulVecLin.comp (eigBlockPart a B).mulVecLin=
      (eigBlockPart a B).mulVecLin.comp (eigBlockProjection a (a i)).mulVecLin
    rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul]
    exact congrArg Matrix.mulVecLin he.eq
  have hpL : p.comp L=L.comp p := by
    dsimp [L]
    rw [LinearMap.comp_sub,LinearMap.sub_comp,hpc,LinearMap.comp_smul,LinearMap.smul_comp,
      Module.End.one_eq_id,LinearMap.comp_id,LinearMap.id_comp]
  have hLpz : L (p z)=0 := by
    rw [← LinearMap.comp_apply,← hpL,LinearMap.comp_apply,hLz,map_zero]
  have hLpx : L (p x)=p z := by
    rw [← LinearMap.comp_apply,← hpL,LinearMap.comp_apply,hx]
  have hpz0 : p z=0 := by
    rcases rankOneComm_block_one_way a B hcomm (a i) with hin|hout
    · have hpA : p.comp A=C.comp p := by
        change (eigBlockProjection a (a i)).mulVecLin.comp B.mulVecLin=
          (eigBlockPart a B).mulVecLin.comp (eigBlockProjection a (a i)).mulVecLin
        rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul]
        exact congrArg Matrix.mulVecLin (eigBlockProjection_incoming a B (a i) hin)
      have hpN : p.comp N=L.comp p := by
        dsimp [N,L]
        rw [LinearMap.comp_sub,LinearMap.sub_comp,hpA,LinearMap.comp_smul,LinearMap.smul_comp,
          Module.End.one_eq_id,LinearMap.comp_id,LinearMap.id_comp]
      -- A maps to the diagonal-block operator through p; p(Nx) belongs
      -- to the sum of C-eigenspaces other than d.
      let R := ⨆ c ∈ ({d}ᶜ : Set K), C.eigenspace c
      have hd : Disjoint (C.eigenspace d) R :=
        C.eigenspaces_iSupIndep.disjoint_biSup (by simp)
      have hr : (p.comp N).range≤R := by
        rw [← Submodule.map_top,← eigenspace_span_of_no_defect A hB,Submodule.map_iSup]
        apply iSup_le
        intro c
        rintro _ ⟨v,hv,rfl⟩
        have hcv := Module.End.mem_eigenspace_iff.mp hv
        have hcp : C (p v)=c • p v := by
          calc
            C (p v)=p (A v):=(LinearMap.congr_fun hpA v).symm
            _=c • p v:=by rw [hcv,map_smul]
        by_cases hc:c=d
        · have hvz : (p.comp N) v=0 := by
            change p (A v-d • v)=0
            rw [hcv,hc,sub_self,map_zero]
          rw [hvz]
          exact R.zero_mem
        · apply Submodule.mem_iSup_of_mem c
          apply Submodule.mem_iSup_of_mem (by simpa using hc : c∈({d}ᶜ : Set K))
          change p (A v-d • v)∈C.eigenspace c
          rw [hcv,← sub_smul,map_smul]
          exact Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr hcp)
      have hR : p z∈R := by
        apply hr
        refine ⟨x,?_⟩
        rw [hpN]
        exact hLpx
      have hE : p z∈C.eigenspace d := by
        rw [Module.End.eigenspace_def]
        exact LinearMap.mem_ker.mpr hLpz
      have hm : p z∈C.eigenspace d⊓R := ⟨hE,hR⟩
      rwa [hd.eq_bot,Submodule.mem_bot] at hm
    · have hAp : A.comp p=p.comp C := by
        change B.mulVecLin.comp (eigBlockProjection a (a i)).mulVecLin=
          (eigBlockProjection a (a i)).mulVecLin.comp (eigBlockPart a B).mulVecLin
        rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul]
        exact congrArg Matrix.mulVecLin (eigBlockProjection_outgoing a B (a i) hout)
      have hNp : N.comp p=p.comp L := by
        dsimp [N,L]
        rw [LinearMap.comp_sub,LinearMap.sub_comp,hAp,LinearMap.comp_smul,LinearMap.smul_comp,
          Module.End.one_eq_id,LinearMap.comp_id,LinearMap.id_comp]
      have hpN : N.comp p=L.comp p := hNp.trans hpL
      have hNz : N (p z)=0 := by rw [← LinearMap.comp_apply,hpN,LinearMap.comp_apply,hLpz]
      have hm : p z∈N.ker⊓N.range := ⟨LinearMap.mem_ker.mpr hNz,⟨p x,by
        rw [← LinearMap.comp_apply,hpN,LinearMap.comp_apply,hLpx]⟩⟩
      have hh : N.ker⊓N.range=⊥:=hB d
      rwa [hh,Submodule.mem_bot] at hm
  have he:=congrFun hpz0 i
  simpa [p,eigBlockProjection,Matrix.mulVecLin_apply,Matrix.mulVec_diagonal] using he

#print axioms rankOneComm_block_one_way
#print axioms eigBlockPart_no_defect
end M3Native
