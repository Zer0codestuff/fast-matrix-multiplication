import E1430Proof04
import E1430Proof05A


/- Exact body of BSplitRowGeometry1430.lean; imports hoisted. -/
/-! The two B-plane groups give two distinct physical U-row planes
through the old B0 row. After contraction by the old A0 row, both
intersect the annihilator of the old A0 column along distinct lines. -/
open scoped Matrix BigOperators
namespace M3Low1430
open M3Low223 M3Low627 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

theorem contraction_in_row_plane1430 (M:M3Low223.Mat3 (K:=K)) (v w:Fin 3→K)
    (h:M.transpose∈columnBank (dotLin w).ker):
    Matrix.vecMul v M∈(dotLin w).ker:=by
  change Matrix.vecMul v M∈(dotLin w).ker
  have he:Matrix.vecMul v M=∑i,v i • (fun j=>M i j):=by
    funext j
    simp [Matrix.vecMul,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (h i))

theorem shared_old_row1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (j:Fin 2):dotProduct (E.w j) (R.B.row 0)=0:=by
  have hi:(0:Fin 21)∉E.G j:=by
    intro hi
    have hh:0∈E.G 0∪E.G 1:=by
      rcases (show j=0∨j=1 by omega) with rfl|rfl
      · exact Finset.mem_union_left _ hi
      · exact Finset.mem_union_right _ hi
    rw [E.partition] at hh
    exact (by decide:(0:Fin 21)∉(Finset.univ\IB8_1430)\B0set1430) hh
  have he:=E.companion j 0 (by decide) hi
  change (R.T.U 0).transpose∈columnBank (dotLin (E.w j)).ker at he
  have hU:R.T.U 0=Matrix.vecMulVec (F.B0.d 0) (R.B.row 0):=F.B0.hV 0
  rw [hU,Matrix.transpose_vecMulVec] at he
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord (F.B0.dNZ 0)
  have hh:=he k
  change (fun p=>R.B.row 0 p*F.B0.d 0 k)∈(dotLin (E.w j)).ker at hh
  have ee:(fun p=>R.B.row 0 p*F.B0.d 0 k)=F.B0.d 0 k • R.B.row 0:=by
    funext p;simp [Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [ee] at hh
  exact LinearMap.mem_ker.mp ((Submodule.smul_mem_iff _ hk).mp hh)

theorem split_contracted_row1430 (R:Raw1430 K)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (i:Fin 21) (j k:Fin 2) (hjk:j≠k) (hi:i∈E.G j):
    dotProduct (E.w k) (wRow (SA1430 R) (R.A.row 0) i)=0∧
    dotProduct (R.A.col 0) (wRow (SA1430 R) (R.A.row 0) i)=0:=by
  have hiU:i∈E.G 0∪E.G 1:=by
    rcases (show j=0∨j=1 by omega) with rfl|rfl
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ hi
  rw [E.partition] at hiU
  have hI:i∉IB8_1430:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hiU).1).2
  have hiK:i∉E.G k:=by
    intro hik
    fin_cases j <;>fin_cases k
    · contradiction
    · exact Finset.disjoint_left.mp E.separate hi hik
    · exact Finset.disjoint_left.mp E.separate hik hi
    · contradiction
  have hContr:wRow (SA1430 R) (R.A.row 0) i∈(dotLin (E.w k)).ker:=
    contraction_in_row_plane1430 (R.T.U i) (R.A.row 0) (E.w k) (E.companion k i hI hiK)
  refine ⟨LinearMap.mem_ker.mp hContr,?_⟩
  have hiA:i∉A0set1430:=by
    intro hA
    have hc:i∈IB8_1430∨i∈B0set1430:=(by decide:A0set1430⊆IB8_1430∪B0set1430) hA |> Finset.mem_union.mp
    rcases hc with h|h
    · exact hI h
    · exact (Finset.mem_sdiff.mp hiU).2 h
  have hz:(SA1430 R).gamma (Matrix.vecMulVec (R.A.col 0) (R.A.row 0)) i=0:=by
    have he:i∉activeSlice (SA1430 R) (Matrix.vecMulVec (R.A.col 0) (R.A.row 0)):=by
      change i∉activeSlice R.T.rotate (Matrix.vecMulVec (R.A.col 0) (R.A.row 0))
      rw [R.A.support 0];exact hiA
    simpa [activeSlice] using he
  rw [gamma_outer_wRow,dotProduct_comm] at hz
  exact hz

theorem two_split_planes_intersection1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (v:Fin 3→K) (hv:v≠0) (h0:dotProduct (E.w 0) v=0)
    (h1:dotProduct (E.w 1) v=0) (hq:dotProduct (R.A.col 0) v=0):False:=by
  let b:=R.B.row 0
  have hb:b≠0:=R.B.rowNZ 0
  have hbq:dotProduct b (R.A.col 0)≠0:=by
    intro hz
    exact (by decide:¬ Disjoint (setsB1430 0) (setsA1430 0)) ((raw1430_geometry R).BA 0 0 |>.mp hz)
  have hsep:v∉K∙b:=by
    intro he
    exact (nonzero_dot_of_span1430 v b (R.A.col 0) he hbq hv) (by rwa [dotProduct_comm])
  have he0:=pair_span_ker1430 b v (E.w 0) hb hsep (E.nonzero 0)
    (shared_old_row1430 R F E 0) h0
  have he1:=pair_span_ker1430 b v (E.w 1) hb hsep (E.nonzero 1)
    (shared_old_row1430 R F E 1) h1
  obtain ⟨r,hr,hne⟩:=row_separated_probe627 (E.w 1) (E.w 0) (E.nonzero 1) E.distinct
  have hh:r∈(dotLin (E.w 1)).ker:=hr
  rw [←he1,he0] at hh
  exact hne (LinearMap.mem_ker.mp hh)

theorem split_ray_separated1430 (R:Raw1430 K) (F:HeldFrames1430 R)
    (E:EightSplit1430 (SB1430 R) (R.B.col 0) IB8_1430 B0set1430)
    (v:Fin 3→K) (hv:v≠0) (i j:Fin 21) (hi:i∈E.G 0) (hj:j∈E.G 1)
    (hi0:wRow (SA1430 R) (R.A.row 0) i≠0) (hj0:wRow (SA1430 R) (R.A.row 0) j≠0)
    (hiv:wRow (SA1430 R) (R.A.row 0) i∈K∙v)
    (hjv:wRow (SA1430 R) (R.A.row 0) j∈K∙v):False:=by
  have h1i:=split_contracted_row1430 R E i 0 1 (by decide) hi
  have h0j:=split_contracted_row1430 R E j 1 0 (by decide) hj
  have hai:=same_span_symm1430 _ _ hi0 hiv
  have haj:=same_span_symm1430 _ _ hj0 hjv
  have hz (u x:Fin 3→K) (h:v∈K∙x) (he:dotProduct u x=0):dotProduct u v=0:=by
    rw [dotProduct_comm] at he ⊢
    exact dot_zero_of_span1430 _ _ _ h he
  exact two_split_planes_intersection1430 R F E v hv
    (hz _ _ haj h0j.1) (hz _ _ hai h1i.1) (hz _ _ hai h1i.2)

#print axioms shared_old_row1430
#print axioms split_contracted_row1430
#print axioms two_split_planes_intersection1430
#print axioms split_ray_separated1430
end M3Low1430
