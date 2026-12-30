import ChartOnePUOverlap730
/-! Corrected PV overlap terminal. The possible old B0-only label 7 is
allowed. Reverse after rotation to the C2 companion row plane, and use
both literal C2 solo selectors. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem chartOne_PV_overlap730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7)
    (hL:A1set⊆I₀) (h7in:7∈I₀) (h9:9∈I₀)
    (h11:11∉I₀) (h12:12∉I₀) (h3out:3∉I₀)
    (E:MixedSeven T.rotate.rotate I₀ A1set ![1,0,1] vec1 ![1,1,0]):False:=by
  classical
  let S:=T.reverse.rotate
  have hex:S.BrentExact:=h.reverse.rotate
  have hsup:activeSlice T.rotate (Matrix.vecMulVec E.t E.b)=insert E.l (I₀\A1set):=E.hsupport
  have hb (i:Fin 21) (hi:i∈I₀) (hn:i∉A1set):T.alpha (Matrix.vecMulVec E.t E.b) i≠0:=by
    have hh:i∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by
      rw [hsup];exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
    simpa [activeSlice,MatrixTape.alpha] using hh
  have hkill (i:Fin 21) (hi:i∉I₀):T.alpha (Matrix.vecMulVec E.t E.b) i=0:=by
    by_contra hn
    have hh:i∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.alpha] using hn
    rw [hsup] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · exact hi (he.symm▸hL E.hl)
    · exact hi (Finset.mem_sdiff.mp hm).1
  have ht02:E.t 0+E.t 2=0:=by simpa [dotProduct,Fin.sum_univ_three] using E.htplane
  have hb2:E.b 2=0:=chartOne_PV_C2_normal C E.t E.b E.ht ht02 (hkill 11 h11) (hkill 12 h12)
  have hα2:=chartOne_PV_mixed2 C E.t E.b (hb 7 h7in (by decide)) (hb 9 h9 (by decide))
  have hl:E.l=2:=by
    have hh:2∈activeSlice T.rotate (Matrix.vecMulVec E.t E.b):=by simpa [activeSlice,MatrixTape.alpha] using hα2
    rw [hsup] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · exact he.symm
    · exact False.elim ((Finset.mem_sdiff.mp hm).2 (by decide))
  let O:=I₀\A1set
  have hspan:activeU S.rotate.rotate O=pointBank E.b⊔K∙S.W 2:=by
    simpa [O,S,MatrixTape.reverse,MatrixTape.rotate,hl] using E.hUspan
  have hli:LinearIndependent K (fun i:{j // j∈O}=>S.W i.val):=by
    simpa [O,S,MatrixTape.reverse,MatrixTape.rotate] using E.hUli
  have hW2:S.W 2=Matrix.vecMulVec ![1,1,0] vec0:=by
    change (T.W 2).transpose=_
    rw [C.W2,Matrix.transpose_vecMulVec]
  have hw2:wRow S vec2 2=0:=by
    rw [wRow_outer _ _ _ _ _ hW2];simp [dotProduct,Fin.sum_univ_three,vec2]
  have hWO:∀i∈O,S.W i∈pointBank E.b⊔K∙S.W 2:=by
    intro i hi
    rw [←hspan];exact activeU_mem S.rotate.rotate O i hi
  have hdot:dotProduct vec2 E.b=0:=by simpa [dotProduct,Fin.sum_univ_three,vec2] using hb2
  have hsub:I₀⊆plane730 S vec2:=by
    intro i hi
    rw [mem_plane730]
    by_cases hj:i∈A1set
    · simp [A1set] at hj
      rcases hj with rfl|rfl|rfl
      · exact hw2
      · have hh:S.W 4=Matrix.vecMulVec ![1,1,0] ![C.d-1,1,-C.d]:=by
          change (T.W 4).transpose=_
          rw [C.W4,Matrix.transpose_vecMulVec]
        rw [wRow_outer _ _ _ _ _ hh];simp [dotProduct,Fin.sum_univ_three,vec2]
      · have hh:S.W 6=Matrix.vecMulVec ![1,1,0] ![-1,0,1]:=by
          change (T.W 6).transpose=_
          rw [C.W6,Matrix.transpose_vecMulVec]
        rw [wRow_outer _ _ _ _ _ hh];simp [dotProduct,Fin.sum_univ_three,vec2]
    · exact wRow_join_zero730 vec2 E.b 2 i hdot hw2 (hWO i (Finset.mem_sdiff.mpr ⟨hi,hj⟩))
  have hC2:activeSlice S (Matrix.vecMulVec vec0 vec2)=C2set:=
    (activeSlice_reverse_rotate_outer T vec2 vec0).trans C.stations.C2
  have hC1:activeSlice S (Matrix.vecMulVec vec1 vec1)=C1set:=
    (activeSlice_reverse_rotate_outer T vec1 vec1).trans C.stations.C1
  have hA1:activeSlice S.rotate.rotate (Matrix.vecMulVec ![1,1,0] vec1)=A1set:=
    (reverse_alpha730 T vec1 ![1,1,0]).trans C.stations.A1
  have hcap:(plane730 S vec2).card≤7:=by
    apply plane730_le_seven hex vec0 vec1 vec2 vec1 vec0_ne730 vec1_ne730 vec2_ne730 vec1_ne730
      (by rw [hC2];decide) (by rw [hC1];decide)
      (by rw [hC2,hC1];decide) 1 (by rw [hC1];decide)
    have hh:S.W 1=Matrix.vecMulVec ![0,1,1] vec1:=by
      change (T.W 1).transpose=_
      rw [C.W1,Matrix.transpose_vecMulVec]
    rw [wRow_outer _ _ _ _ _ hh]
    simpa [dotProduct,Fin.sum_univ_three,vec2] using vec1_ne730 (K:=K)
  have hcomp:I₀=plane730 S vec2:=Finset.eq_of_subset_of_card_le hsub (h7.symm ▸ hcap)
  have hun:I₀=A1set∪O:=by
    ext i
    change i∈I₀↔i∈A1set∪(I₀\A1set)
    constructor
    · intro hi
      by_cases hm:i∈A1set
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with hm|hm
      · exact hL hm
      · exact (Finset.mem_sdiff.mp hm).1
  have hd:Disjoint A1set O:=Finset.disjoint_sdiff
  have hnov (X:Fin 21) (hx:X=11∨X=12):∀H,CAtom S.rotate H→X∉H:=by
    intro H hH
    obtain ⟨hc,a,r,ha,hr,hH⟩:=hH
    have hh:CAtom T.rotate.rotate H:=⟨hc,r,a,hr,ha,(reverse_beta730 T r a).symm.trans hH⟩
    rcases C.stations.allB H hh with rfl|rfl <;>rcases hx with rfl|rfl <;> decide
  have hV11:S.V 11=Matrix.vecMulVec ![0,-C.z,1] vec2:=by
    change (T.U 11).transpose=_
    rw [C.U11,Matrix.transpose_vecMulVec]
  have hV12:S.V 12=Matrix.vecMulVec vec1 vec2:=by
    change (T.U 12).transpose=_
    rw [C.U12,Matrix.transpose_vecMulVec]
  obtain ⟨p11,_,hα1,hs11⟩:=companion_mixed_selector730 hex vec0 vec2 ![1,1,0] vec1 E.b
    vec0_ne730 vec2_ne730 v110_ne730 vec1_ne730 E.hb (Ne.symm E.hbline)
    I₀ A1set O h7 hcomp (by decide) hA1 hun hd ⟨2,by decide⟩ hWO hli
    (by rw [hC2];decide) ![0,-C.z,1] (by intro hz;have he:=congrFun hz 2;simpa using he)
    11 (by rw [hC2];decide) hV11 (hnov 11 (Or.inl rfl))
  obtain ⟨p12,_,hα2,hs12⟩:=companion_mixed_selector730 hex vec0 vec2 ![1,1,0] vec1 E.b
    vec0_ne730 vec2_ne730 v110_ne730 vec1_ne730 E.hb (Ne.symm E.hbline)
    I₀ A1set O h7 hcomp (by decide) hA1 hun hd ⟨2,by decide⟩ hWO hli
    (by rw [hC2];decide) vec1 vec1_ne730 12 (by rw [hC2];decide) hV12 (hnov 12 (Or.inr rfl))
  have transfer (q p:Fin 3→K) (i:Fin 21):
      S.alpha (Matrix.vecMulVec q p) i≠0↔T.beta (Matrix.vecMulVec p q) i≠0:=by
    have he:=reverse_beta730 T p q
    change activeSlice S.rotate (Matrix.vecMulVec q p)=activeSlice T.rotate.rotate (Matrix.vecMulVec p q) at he
    have hh:=Finset.ext_iff.mp he i
    simpa [activeSlice,MatrixTape.alpha,MatrixTape.beta] using hh
  exact chartOne_PV_overlap_scalar_false C p11 p12 ((transfer _ _ 2).mp hα1)
    (by by_contra hn;exact (transfer _ _ 3).mpr hn (hs11 3 h3out (by decide)))
    ((transfer _ _ 2).mp hα2)
    (by by_contra hn;exact (transfer _ _ 3).mpr hn (hs12 3 h3out (by decide)))

#print axioms chartOne_PV_overlap730
end M3Low223
