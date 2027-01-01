import E630Proof06
import NativeSlice


/- Exact body of SliceActive630.lean; imports hoisted. -/
/-! Exact active projected slice factorization, Sylvester and physical
range inclusion. SOURCE DRAFT. -/
open scoped Matrix BigOperators
namespace M3Low630
open M3Low627 M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

noncomputable def activeUnknown630 (T:Tape730 (K:=K)):Finset (Fin 21):=by
  classical
  exact unknown627.filter (fun i=>T.gamma sliceTest630 i≠0)

theorem mem_activeUnknown630 (T:Tape730 (K:=K)) (i:Fin 21):
    i∈activeUnknown630 T↔i∈unknown627∧T.gamma sliceTest630 i≠0:=by
  classical
  simp [activeUnknown630]

theorem activeUnknown_subset630 (T:Tape730 (K:=K)):activeUnknown630 T⊆unknown627:=by
  intro i hi;exact ((mem_activeUnknown630 T i).mp hi).1

def Umat630 (T:Tape730 (K:=K)) (G:Finset (Fin 21)):Matrix (Fin 7) G K:=
  fun i j=>projSeven630 (T.U j.val) i

def Vmat630 (T:Tape730 (K:=K)) (G:Finset (Fin 21)):Matrix G (Fin 7) K:=
  fun i j=>T.gamma sliceTest630 i.val*projSeven630 (T.V i.val) j

noncomputable def actualSlice630 {T:Tape730 (K:=K)} (C:ExactTable630 T):Matrix (Fin 7) (Fin 7) K:=
  sliceMatrix630 C.p (-T.gamma sliceTest630 10) (-T.gamma sliceTest630 11) (-T.gamma sliceTest630 12)

theorem slice_active_product630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Umat630 T (activeUnknown630 T)*Vmat630 T (activeUnknown630 T)=actualSlice630 C:=by
  classical
  rw [actualSlice630,←slice_matrix_eq630 C]
  let G:=activeUnknown630 T
  have he:(∑k∈G,T.gamma sliceTest630 k •
      Matrix.vecMulVec (projSeven630 (T.U k)) (projSeven630 (T.V k)))=
      ∑k∈unknown627,T.gamma sliceTest630 k •
      Matrix.vecMulVec (projSeven630 (T.U k)) (projSeven630 (T.V k)):=by
    apply Finset.sum_subset (activeUnknown_subset630 T)
    intro k hk hnot
    have hz:T.gamma sliceTest630 k=0:=by
      by_contra hn
      exact hnot ((mem_activeUnknown630 T k).mpr ⟨hk,hn⟩)
    rw [hz,zero_smul]
  rw [←he]
  ext i j
  simp only [Matrix.mul_apply,Umat630,Vmat630,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul]
  change (∑k:G,projSeven630 (T.U k.val) i*
      (T.gamma sliceTest630 k.val*projSeven630 (T.V k.val) j))=
    ∑k∈G,T.gamma sliceTest630 k*(projSeven630 (T.U k) i*projSeven630 (T.V k) j)
  rw [Finset.sum_subtype G (fun _=>Iff.rfl)
    (fun k:Fin 21=>T.gamma sliceTest630 k*(projSeven630 (T.U k) i*projSeven630 (T.V k) j))]
  apply Finset.sum_congr rfl
  intro k hk;ring

theorem Umat_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (G:Finset (Fin 21))
    (hG:G⊆unknown627):(Umat630 T G).rank=Module.finrank K (labelSpan (K:=K) T.U G):=by
  rw [←Matrix.finrank_span_range_col]
  exact proj_U_rank630 C G hG

theorem Vmat_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T)
    (G:Finset (Fin 21)) (hG:G⊆activeUnknown630 T):
    (Vmat630 T G).rank=Module.finrank K (labelSpan (K:=K) T.V G):=by
  rw [←Matrix.finrank_span_range_row]
  change Module.finrank K (Submodule.span K (Set.range fun i:G=>
    T.gamma sliceTest630 i.val • projSeven630 (T.V i.val)))=_
  rw [weighted_span (fun i:G=>projSeven630 (T.V i.val)) (fun i:G=>T.gamma sliceTest630 i.val)
    (fun i=>((mem_activeUnknown630 T i).mp (hG i.property)).2)]
  exact proj_V_rank630 C G (hG.trans (activeUnknown_subset630 T))

theorem active_lower_U630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (G:Finset (Fin 21))
    (hG:G⊆unknown627):G.card≤Module.finrank K (labelSpan (K:=K) T.U G)+1:=by
  have hh:=activeU_union_gap627 T G unknown627
  rw [Finset.union_eq_right.mpr hG] at hh
  change Module.finrank K (labelSpan (K:=K) T.U unknown627)≤
    Module.finrank K (labelSpan (K:=K) T.U G)+(unknown627\G).card at hh
  rw [unknown_U_rank630 C,Finset.card_sdiff_of_subset hG,unknown627_card] at hh
  have hc:=Finset.card_le_card hG
  rw [unknown627_card] at hc
  omega

theorem active_lower_V630 {T:Tape730 (K:=K)} (C:ExactTable630 T) (G:Finset (Fin 21))
    (hG:G⊆unknown627):G.card≤Module.finrank K (labelSpan (K:=K) T.V G)+1:=by
  have hh:=activeU_union_gap627 T.rotate G unknown627
  rw [Finset.union_eq_right.mpr hG] at hh
  change Module.finrank K (labelSpan (K:=K) T.V unknown627)≤
    Module.finrank K (labelSpan (K:=K) T.V G)+(unknown627\G).card at hh
  rw [unknown_V_rank630 C,Finset.card_sdiff_of_subset hG,unknown627_card] at hh
  have hc:=Finset.card_le_card hG
  rw [unknown627_card] at hc
  omega

noncomputable def sliceUspace630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Submodule K (M3Low223.Mat3 (K:=K)):=(actualSlice630 C).mulVecLin.range.map liftU630

noncomputable def sliceVspace630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Submodule K (M3Low223.Mat3 (K:=K)):=(actualSlice630 C).transpose.mulVecLin.range.map liftV630

theorem sliceUspace_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Module.finrank K (sliceUspace630 C)=(actualSlice630 C).rank:=by
  rw [sliceUspace630,←(Submodule.equivMapOfInjective liftU630 liftU_injective630 _).finrank_eq,
    Matrix.finrank_range_mulVecLin]

theorem sliceVspace_rank630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    Module.finrank K (sliceVspace630 C)=(actualSlice630 C).rank:=by
  rw [sliceVspace630,←(Submodule.equivMapOfInjective liftV630 liftV_injective630 _).finrank_eq,
    Matrix.finrank_range_mulVecLin,Matrix.rank_transpose]

theorem sliceUspace_le630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    sliceUspace630 C≤labelSpan (K:=K) T.U (activeUnknown630 T):=by
  let G:=activeUnknown630 T
  have he:(Umat630 T G).mulVecLin.range=labelSpan (K:=K) (fun i=>projSeven630 (T.U i)) G:=by
    rw [Matrix.range_mulVecLin];rfl
  have hle:(actualSlice630 C).mulVecLin.range≤(Umat630 T G).mulVecLin.range:=by
    rw [←slice_active_product630 C,Matrix.mulVecLin_mul]
    rintro u ⟨v,rfl⟩
    exact ⟨(Vmat630 T G).mulVecLin v,rfl⟩
  have hm:=Submodule.map_mono (f:=liftU630) hle
  rw [he,literal_span_lift630 liftU630 T.U G
    (fun i hi=>unknown_U_lift630 C i (activeUnknown_subset630 T hi))] at hm
  exact hm

theorem sliceVspace_le630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    sliceVspace630 C≤labelSpan (K:=K) T.V (activeUnknown630 T):=by
  let G:=activeUnknown630 T
  have he:(Vmat630 T G).transpose.mulVecLin.range=
      labelSpan (K:=K) (fun i=>projSeven630 (T.V i)) G:=by
    rw [Matrix.range_mulVecLin]
    change Submodule.span K (Set.range fun i:G=>T.gamma sliceTest630 i.val•projSeven630 (T.V i.val))=_
    exact weighted_span (fun i:G=>projSeven630 (T.V i.val)) (fun i:G=>T.gamma sliceTest630 i.val)
      (fun i=>((mem_activeUnknown630 T i).mp i.property).2)
  have hle:(actualSlice630 C).transpose.mulVecLin.range≤(Vmat630 T G).transpose.mulVecLin.range:=by
    rw [←slice_active_product630 C,Matrix.transpose_mul,Matrix.mulVecLin_mul]
    rintro u ⟨v,rfl⟩
    exact ⟨(Umat630 T G).transpose.mulVecLin v,rfl⟩
  have hm:=Submodule.map_mono (f:=liftV630) hle
  rw [he,literal_span_lift630 liftV630 T.V G
    (fun i hi=>unknown_V_lift630 C i (activeUnknown_subset630 T hi))] at hm
  exact hm

theorem slice_sylvester630 {T:Tape730 (K:=K)} (C:ExactTable630 T):
    let G:=activeUnknown630 T
    let rU:=Module.finrank K (labelSpan (K:=K) T.U G)
    let rV:=Module.finrank K (labelSpan (K:=K) T.V G)
    rU+rV≤G.card+(actualSlice630 C).rank:=by
  let G:=activeUnknown630 T
  have hs:=sylvester_dim (Vmat630 T G).mulVecLin (Umat630 T G).mulVecLin
  rw [Matrix.finrank_range_mulVecLin,Matrix.finrank_range_mulVecLin,←Matrix.mulVecLin_mul,
    Matrix.finrank_range_mulVecLin,slice_active_product630 C,
    Umat_rank630 C G (activeUnknown_subset630 T),Vmat_rank630 C G le_rfl] at hs
  simpa [Module.finrank_pi_fintype,Fintype.card_coe,add_comm] using hs

#print axioms slice_active_product630
#print axioms slice_sylvester630
#print axioms sliceUspace_le630
#print axioms sliceVspace_le630
end M3Low630
