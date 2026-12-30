import OneMissSetup
import ExactPlaneEight
import AtomCountTransport

/-! Literal plane and the two B-other crossing directions.  These
directions remain distinct after projecting by the selected C row. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223 M3Integration
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

noncomputable def planeLabels (T:Tape) (r:Fin 3→K):Finset I:=by
  classical
  exact Finset.univ.filter (fun i=>wRow T r i=0)

@[simp] theorem mem_planeLabels (T:Tape) (r:Fin 3→K) (i:I):
    i∈planeLabels T r ↔ wRow T r i=0:=by
  classical
  simp [planeLabels]

theorem planeLabels_le_eight {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (r:Fin 3→K) (hr:r≠0) : (planeLabels T r).card≤8 := by
  have he:=nonzeroForm_ker_finrank (dotLin r) (fun hz=>hr (dotLin_injective (by simpa using hz)))
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
  exact exact_plane_capacity8 h.rotate.rotate hI (dotLin r).ker (by omega)
    (planeLabels T r) (fun i hi=>(wRow_eq_zero_iff T r i).mp ((mem_planeLabels T r i).mp hi))

namespace OneMissIncidence

theorem miss_orth {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {D:M3OneMiss.OneMissStations (K:=K) (I:=I) T} (J:M3OneMiss.OneMissIncidence (K:=K) (I:=I) D) (h:T.BrentExact):dotProduct (D.r J.c) (D.t 0)=0:=by
  apply (opposite_pairing_zero_iff_disjoint h.rotate.rotate
    (D.a J.c) (D.r J.c) (D.t 0) (D.b 0) (D.aNZ J.c) (D.tNZ 0) (D.bNZ 0)
    (by simp) (D.B3 0)).mpr
  rw [rotate_three,D.Ceq,D.Beq]
  exact J.missDisjoint.symm

theorem other_orth_ne {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {D:M3OneMiss.OneMissStations (K:=K) (I:=I) T} (J:M3OneMiss.OneMissIncidence (K:=K) (I:=I) D) (h:T.BrentExact):dotProduct (D.r J.c) (D.t 1)≠0:=by
  intro hz
  have he:Disjoint (activeSlice T.rotate.rotate.rotate (Matrix.vecMulVec (D.a J.c) (D.r J.c)))
      (activeSlice T.rotate.rotate (Matrix.vecMulVec (D.t 1) (D.b 1))) :=
    (opposite_pairing_zero_iff_disjoint h.rotate.rotate
      (D.a J.c) (D.r J.c) (D.t 1) (D.b 1) (D.aNZ J.c) (D.tNZ 1) (D.bNZ 1)
      (by simp) (D.B3 1)).mp hz
  rw [rotate_three,D.Ceq,D.Beq] at he
  obtain ⟨i,hi⟩:=J.otherHit
  exact Finset.disjoint_left.mp he (Finset.mem_inter.mp hi).1 (Finset.mem_inter.mp hi).2

theorem y_nonzero_distinct {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {D:M3OneMiss.OneMissStations (K:=K) (I:=I) T} (J:M3OneMiss.OneMissIncidence (K:=K) (I:=I) D)
    (h:T.BrentExact):
    (∀j,wRow T (D.r J.c) (J.y j)≠0) ∧
    wRow T (D.r J.c) (J.y 0)∉K∙wRow T (D.r J.c) (J.y 1) := by
  classical
  let L:=activeSlice T.rotate.rotate (Matrix.vecMulVec (D.t 1) (D.b 1))
  let j:Fin 2→{i // i∈L}:=fun k=>⟨J.y k,by change J.y k∈activeSlice T.rotate.rotate _;rw [D.Beq];exact J.yOther k⟩
  have hjne:j 0≠j 1:=fun he=>J.yNe (congrArg Subtype.val he)
  obtain ⟨b,d,hfac,hrec⟩:=rankOne_support3_reciprocal h.rotate.rotate
    (D.t 1) (D.b 1) (D.tNZ 1) (D.bNZ 1) (by simp) (D.B3 1)
  have hc:=J.other_orth_ne h
  have hw (k:Fin 2):wRow T (D.r J.c) (J.y k)=dotProduct (D.r J.c) (D.t 1) • b (j k):=
    wRow_outer T _ _ _ _ (hfac (j k)).1
  have hn (k:Fin 2):b (j k)≠0:=by
    intro hz
    have hh:=hrec (j k) (j k)
    rw [hz,dotProduct_zero,mul_zero,if_pos rfl] at hh
    exact zero_ne_one hh
  refine ⟨fun k=>by rw [hw];exact smul_ne_zero hc (hn k),?_⟩
  intro hm
  obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp hm
  rw [hw 0,hw 1] at hz
  have he:=congrArg (dotProduct (d (j 0))) hz
  have hαnz:T.rotate.rotate.gamma (Matrix.vecMulVec (D.t 1) (D.b 1)) (j 0)≠0:=
    (Finset.mem_filter.mp (j 0).property).2
  have hzero:dotProduct (d (j 0)) (b (j 1))=0:=by
    have hh:=hrec (j 0) (j 1)
    rw [if_neg hjne] at hh
    exact (mul_eq_zero.mp hh).resolve_left hαnz
  have hnon:dotProduct (d (j 0)) (b (j 0))≠0:=by
    intro hz
    have hh:=hrec (j 0) (j 0)
    rw [hz,mul_zero,if_pos rfl] at hh
    exact zero_ne_one hh
  simp only [dotProduct_smul,hzero,smul_zero] at he
  exact (smul_ne_zero hc hnon) he.symm

theorem only_old_B_in_plane {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {D:M3OneMiss.OneMissStations (K:=K) (I:=I) T} (J:M3OneMiss.OneMissIncidence (K:=K) (I:=I) D) (h:T.BrentExact)
    (H:Finset I) (hH:∀i∈H,wRow T (D.r J.c) i=0)
    (G:Finset I) (hG:G⊆H) (hAtom:CAtom T.rotate.rotate G):G=D.B 0:=by
  rcases D.Bcover G hAtom with he|he
  · exact he
  · exfalso
    have hh:=hH (J.y 0) (hG (he.symm ▸ J.yOther 0))
    exact (J.y_nonzero_distinct h).1 0 hh

theorem plane8_impossible {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {D:M3OneMiss.OneMissStations (K:=K) (I:=I) T} (J:M3OneMiss.OneMissIncidence (K:=K) (I:=I) D) (h:T.BrentExact) (hI:Fintype.card I≤21)
    (H:Finset I) (h8:H.card=8) (hH:∀i∈H,wRow T (D.r J.c) i=0):False:=by
  have hcross:=exact_saturated_plane8_no_cross h hI (D.a J.c) (D.a (J.cy 0))
    (D.r J.c) (D.r (J.cy 0)) (D.aNZ J.c) (D.aNZ (J.cy 0)) (D.rNZ J.c) (D.rNZ (J.cy 0))
    (D.C3 J.c) (D.C3 (J.cy 0))
    (by rw [D.Ceq,D.Ceq];exact D.Cdisjoint J.c (J.cy 0) (J.cyNe 0).symm)
    H h8 hH
  have hy:J.y 0∈H:=by
    apply hcross
    rw [D.Ceq]
    exact J.yC 0
  exact (J.y_nonzero_distinct h).1 0 (hH _ hy)

end OneMissIncidence

#print axioms planeLabels_le_eight
#print axioms OneMissIncidence.miss_orth
#print axioms OneMissIncidence.other_orth_ne
#print axioms OneMissIncidence.y_nonzero_distinct
#print axioms OneMissIncidence.only_old_B_in_plane
#print axioms OneMissIncidence.plane8_impossible
end M3OneMiss
