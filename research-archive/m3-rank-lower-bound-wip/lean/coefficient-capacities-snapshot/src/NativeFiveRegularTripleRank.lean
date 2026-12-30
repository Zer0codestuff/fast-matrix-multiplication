import NativeFiveRegularPair
import NativeDiagonalPairSingular
import PencilTripleEigenbasis
/-! In the absence of regular coordinate pairs, any coordinate of a
regular triple is rank one. Thus a rank-two coordinate can occur only
in singular coordinate triples, exactly the isotropic-chart premise. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K Q I:Type*} [Field K] [IsAlgClosed K] [Fintype Q] [Fintype I] [Nonempty Q]

theorem native_regular_cut_rank_le_one
    {T:MatrixTape K (Fin 3) Q (Fin 3) I} (h:T.BrentExact) (hq:Fintype.card Q=3)
    (G:Finset I) (E:Submodule K (Matrix (Fin 3) (Fin 3) K)) (hE:supported T G E)
    (h13:G.card≤13) (b:LiteralTestBasis T G E 5)
    (hNoPair:∀ J:Finset (Fin 5),J.card≤2→∀ C∈b.cut J,C.det=0)
    (L:Finset (Fin 5)) (hL:L.card≤3) (k:Fin 5) (hk:k∈L)
    (A:Matrix (Fin 3) (Fin 3) K) (hAc:A∈b.cut L) (hA:A.det≠0) :
    (b.test k).val.rank≤1 := by
  classical
  have hc3:L.card=3 := by
    by_contra hn
    exact hA (hNoPair L (by omega) A hAc)
  have hc2 : (L.erase k).card=2 := by rw [Finset.card_erase_of_mem hk,hc3]
  obtain ⟨i,j,hij,he⟩:=Finset.card_eq_two.mp hc2
  have hei : i∈L.erase k := by rw [he]; simp
  have hej : j∈L.erase k := by rw [he]; simp
  have hi := (Finset.mem_erase.mp hei).2
  have hj := (Finset.mem_erase.mp hej).2
  have hL' : L={k,i,j} := by rw [← Finset.insert_erase hk,he]
  have hcard : (b.cutSupport L).card≤11:=by rw [b.cut_card,hc3]; omega
  have hh:=native_regular_relative_commuting h (by simp) hq (b.cutSupport L) (b.cut L)
    (b.cut_supported L hE) hcard A hAc hA
  let X:=(b.test k).val
  let Y:=(b.test i).val
  let Z:=(b.test j).val
  have hX : X∈b.cut L:=b.test_mem_cut L k hk
  have hY : Y∈b.cut L:=b.test_mem_cut L i hi
  have hZ : Z∈b.cut L:=b.test_mem_cut L j hj
  let X' : Module.End K (Fin 3→K):=(A⁻¹*X).mulVecLin
  let Y' : Module.End K (Fin 3→K):=(A⁻¹*Y).mulVecLin
  let Z' : Module.End K (Fin 3→K):=(A⁻¹*Z).mulVecLin
  have hcomm (C D:Matrix (Fin 3) (Fin 3) K) (hC:C∈b.cut L) (hD:D∈b.cut L) :
      Commute (A⁻¹*C).mulVecLin (A⁻¹*D).mulVecLin := by
    change (A⁻¹*C).mulVecLin.comp (A⁻¹*D).mulVecLin=(A⁻¹*D).mulVecLin.comp (A⁻¹*C).mulVecLin
    rw [← Matrix.mulVecLin_mul,← Matrix.mulVecLin_mul,(hh.2 C hC D hD).eq]
  obtain ⟨b0,x0,y0,z0,hx0,hy0,hz0⟩:=simultaneous_triple_eigenbasis_of_no_defect X' Y' Z'
    (hcomm X Y hX hY) (hcomm X Z hX hZ) (hcomm Y Z hY hZ)
    (hh.1 X hX) (hh.1 Y hY) (hh.1 Z hZ)
  have hd : Module.finrank K (Fin 3→K)=3 := by simp
  let e:=finCongr hd
  let B:=b0.reindex e
  let x:=x0 ∘ e.symm
  let y:=y0 ∘ e.symm
  let z:=z0 ∘ e.symm
  have hx (l:Fin 3):X' (B l)=x l • B l:=by simpa [B,x] using hx0 (e.symm l)
  have hy (l:Fin 3):Y' (B l)=y l • B l:=by simpa [B,y] using hy0 (e.symm l)
  have hz (l:Fin 3):Z' (B l)=z l • B l:=by simpa [B,z] using hz0 (e.symm l)
  have hXY (s t:K) : (s • X+t • Y).det=0 := by
    let J:Finset (Fin 5):={k,i}
    have hJ : J.card≤2 := by
      change ({k,i}:Finset (Fin 5)).card≤2
      have hh:=Finset.card_insert_le k ({i}:Finset (Fin 5))
      simp at hh
      omega
    apply hNoPair J hJ
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (b.test_mem_cut J k (by simp [J])))
      (Submodule.smul_mem _ _ (b.test_mem_cut J i (by simp [J])))
  have hXZ (s t:K) : (s • X+t • Z).det=0 := by
    let J:Finset (Fin 5):={k,j}
    have hJ : J.card≤2 := by
      change ({k,j}:Finset (Fin 5)).card≤2
      have hh:=Finset.card_insert_le k ({j}:Finset (Fin 5))
      simp at hh
      omega
    apply hNoPair J hJ
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (b.test_mem_cut J k (by simp [J])))
      (Submodule.smul_mem _ _ (b.test_mem_cut J j (by simp [J])))
  obtain ⟨p,hxp,hyp⟩:=diagonal_pair_has_common_zero A X Y B x y hx hy hXY
  obtain ⟨q,hxq,hzq⟩:=diagonal_pair_has_common_zero A X Z B x z hx hz hXZ
  have hpq:p≠q := by
    intro he
    have hzp:z p=0:=he.symm ▸ hzq
    have hX0 : (A⁻¹*X).mulVec (B p)=0 := by rw [← Matrix.mulVecLin_apply,show (A⁻¹*X).mulVecLin=X' from rfl,hx,hxp,zero_smul]
    have hY0 : (A⁻¹*Y).mulVec (B p)=0 := by rw [← Matrix.mulVecLin_apply,show (A⁻¹*Y).mulVecLin=Y' from rfl,hy,hyp,zero_smul]
    have hZ0 : (A⁻¹*Z).mulVec (B p)=0 := by rw [← Matrix.mulVecLin_apply,show (A⁻¹*Z).mulVecLin=Z' from rfl,hz,hzp,zero_smul]
    let F:Matrix (Fin 3) (Fin 3) K→ₗ[K](Fin 3→K) := {
      toFun C:=(A⁻¹*C).mulVec (B p)
      map_add' C D:=by rw [Matrix.mul_add,Matrix.add_mulVec]
      map_smul' c C:=by rw [Matrix.mul_smul,Matrix.smul_mulVec]; rfl }
    have hcut : b.cut L≤F.ker := by
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      have hlmem:l.val∈({k,i,j}:Finset (Fin 5)) := by rw [← hL']; exact l.property
      rcases Finset.mem_insert.mp hlmem with he|hlmem
      · change F (b.test l.val).val=0
        rw [he]
        exact hX0
      · rcases Finset.mem_insert.mp hlmem with he|he
        · change F (b.test l.val).val=0
          rw [he]
          exact hY0
        · have he':l.val=j:=Finset.mem_singleton.mp he
          change F (b.test l.val).val=0
          rw [he']
          exact hZ0
    have hzA : (A⁻¹*A).mulVec (B p)=0 := LinearMap.mem_ker.mp (hcut hAc)
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec] at hzA
    exact B.ne_zero p hzA
  exact rankOne_of_normalized_diag_two_zeros A X hA B x hx p q hpq hxp hxq

#print axioms native_regular_cut_rank_le_one
end M3Native
