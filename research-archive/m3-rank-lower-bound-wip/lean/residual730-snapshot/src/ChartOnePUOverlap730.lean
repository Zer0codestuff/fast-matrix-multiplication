import MixedCompanionSelector730
import Chart730OverlapScalars
import ExactPlaneSevenMixed
/-! Corrected PU overlap terminal. The extra covered label 5 is allowed;
the same seven labels form an exact companion plane at original C2.
Selectors at both C2 solos force contradictory scalar coordinates. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem wRow_join_zero730 {T:Tape730 (K:=K)} (r a:Fin 3→K)
    (l i:Fin 21) (ha:dotProduct r a=0) (hl:wRow T r l=0)
    (hm:T.W i∈pointBank a⊔K∙T.W l):wRow T r i=0:=by
  obtain ⟨A,hA,B,hB,hAB⟩:=Submodule.mem_sup.mp hm
  obtain ⟨k,hk⟩:=Submodule.mem_span_singleton.mp hB
  funext j
  have he:dotProduct r ((T.W i).col j)=
      dotProduct r (A.col j)+k*dotProduct r ((T.W l).col j):=by
    rw [←hAB,←hk]
    simp [dotProduct,Fin.sum_univ_three,Matrix.col,Matrix.transpose_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring
  change dotProduct r ((T.W i).col j)=0
  rw [he]
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hA j)
  change c•a=A.col j at hc
  rw [←hc,dotProduct_smul,ha,smul_zero]
  have hh:dotProduct r ((T.W l).col j)=0:=congrFun hl j
  rw [hh,mul_zero,zero_add]

theorem chartOne_PU_overlap730 {T:Tape730 (K:=K)} (h:T.BrentExact) (C:Chart730One T)
    (I₀:Finset (Fin 21)) (h7:I₀.card=7) (hI:I₀=plane730 T.reverse vec1)
    (hL:B1set⊆I₀) (h5:5∈I₀) (h9:9∈I₀) (h10:10∈I₀)
    (h11:11∉I₀) (h12:12∉I₀) (h4:4∉I₀)
    (E:MixedSeven T.reverse I₀ B1set vec1 ![1,0,1] vec1):False:=by
  classical
  have hsup:activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t)=insert E.l (I₀\B1set):=by
    rw [←reverse_beta730]
    exact E.hsupport
  have hb (i:Fin 21) (hi:i∈I₀) (hn:i∉B1set):T.beta (Matrix.vecMulVec E.b E.t) i≠0:=by
    have hh:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t):=by
      rw [hsup];exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hi,hn⟩)
    simpa [activeSlice,MatrixTape.beta] using hh
  have hkill (i:Fin 21) (hi:i∉I₀):T.beta (Matrix.vecMulVec E.b E.t) i=0:=by
    by_contra hn
    have hh:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t):=by simpa [activeSlice,MatrixTape.beta] using hn
    rw [hsup] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · exact hi (he.symm▸hL E.hl)
    · exact hi (Finset.mem_sdiff.mp hm).1
  have ht1:E.t 1=0:=by simpa [dotProduct,Fin.sum_univ_three,vec1] using E.htplane
  have hb0:E.b 0=0:=chartOne_PU_C2_normal C E.b E.t E.ht ht1 (hkill 11 h11) (hkill 12 h12)
  have hβ1:=chartOne_PU_mixed1 C E.b E.t (hb 5 h5 (by decide)) (hb 10 h10 (by decide))
  have hl:E.l=1:=by
    have hh:1∈activeSlice T.rotate.rotate (Matrix.vecMulVec E.b E.t):=by simpa [activeSlice,MatrixTape.beta] using hβ1
    rw [hsup] at hh
    rcases Finset.mem_insert.mp hh with he|hm
    · exact he.symm
    · exact False.elim ((Finset.mem_sdiff.mp hm).2 (by decide))
  let O:=I₀\B1set
  have hspan:activeU T.rotate.rotate O=pointBank E.b⊔K∙T.W 1:=by
    simpa [O,MatrixTape.reverse,MatrixTape.rotate,hl] using E.hUspan
  have hli:LinearIndependent K (fun i:{j // j∈O}=>T.W i.val):=by
    simpa [O,MatrixTape.reverse,MatrixTape.rotate] using E.hUli
  have hw1:wRow T vec0 1=0:=by
    rw [wRow_outer _ _ _ _ _ C.W1];simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
  have hWO:∀i∈O,T.W i∈pointBank E.b⊔K∙T.W 1:=by
    intro i hi
    rw [←hspan];exact activeU_mem T.rotate.rotate O i hi
  have hdot:dotProduct vec0 E.b=0:=by simpa [dotProduct,Fin.sum_univ_three,vec0] using hb0
  have hsub:I₀⊆plane730 T vec0:=by
    intro i hi
    rw [mem_plane730]
    by_cases hj:i∈B1set
    · simp [B1set] at hj
      rcases hj with rfl|rfl|rfl
      · exact hw1
      · rw [wRow_outer _ _ _ _ _ C.W3];simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
      · rw [wRow_outer _ _ _ _ _ C.W8];simp [dotProduct,Fin.sum_univ_three,vec0,vec1]
    · exact wRow_join_zero730 vec0 E.b 1 i hdot hw1 (hWO i (Finset.mem_sdiff.mpr ⟨hi,hj⟩))
  have hcap:(plane730 T vec0).card≤7:=by
    apply plane730_le_seven h vec2 vec0 vec0 vecJ vec2_ne730 vec0_ne730 vec0_ne730
      (by intro hz;have hh:=congrFun hz 0;simpa [vecJ] using hh)
      (by rw [C.stations.C2];decide) (by rw [C.stations.C0];decide)
      (by rw [C.stations.C2,C.stations.C0];decide) 2 (by rw [C.stations.C0];decide)
    rw [wRow_outer _ _ _ _ _ C.W2]
    simpa [dotProduct,Fin.sum_univ_three,vec0] using v110_ne730 (K:=K)
  have hcomp:I₀=plane730 T vec0:=Finset.eq_of_subset_of_card_le hsub (h7.symm ▸ hcap)
  have hun:I₀=B1set∪O:=by
    ext i
    change i∈I₀↔i∈B1set∪(I₀\B1set)
    constructor
    · intro hi
      by_cases hm:i∈B1set
      · exact Finset.mem_union_left _ hm
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,hm⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with hm|hm
      · exact hL hm
      · exact (Finset.mem_sdiff.mp hm).1
  have hd:Disjoint B1set O:=Finset.disjoint_sdiff
  have hnov (X:Fin 21) (hx:X=11∨X=12):∀H,CAtom T.rotate H→X∉H:=by
    intro H hH
    rcases C.stations.allA H hH with rfl|rfl <;> rcases hx with rfl|rfl <;> decide
  obtain ⟨p11,_,hα1,hs11⟩:=companion_mixed_selector730 h vec2 vec0 vec1 ![1,0,1] E.b
    vec2_ne730 vec0_ne730 vec1_ne730 v101_ne730 E.hb (Ne.symm E.hbline)
    I₀ B1set O h7 hcomp (by decide) C.stations.B1 hun hd ⟨1,by decide⟩ hWO hli
    (by rw [C.stations.C2];decide) vec2 vec2_ne730 11 (by rw [C.stations.C2];decide)
    C.V11 (hnov 11 (Or.inl rfl))
  obtain ⟨p12,_,hα2,hs12⟩:=companion_mixed_selector730 h vec2 vec0 vec1 ![1,0,1] E.b
    vec2_ne730 vec0_ne730 vec1_ne730 v101_ne730 E.hb (Ne.symm E.hbline)
    I₀ B1set O h7 hcomp (by decide) C.stations.B1 hun hd ⟨1,by decide⟩ hWO hli
    (by rw [C.stations.C2];decide) ![-1,1,C.z]
    (by intro hz;have hh:=congrFun hz 1;simpa using hh) 12 (by rw [C.stations.C2];decide)
    C.V12 (hnov 12 (Or.inr rfl))
  exact chartOne_PU_overlap_scalar_false C p11 p12 hα1 (hs11 4 h4 (by decide)) hα2 (hs12 4 h4 (by decide))

#print axioms wRow_join_zero730
#print axioms chartOne_PU_overlap730
end M3Low223
