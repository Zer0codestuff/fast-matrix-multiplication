import GaleTripleSingleton
import CapacityIntegration

/-! The three-label X-nonzero case produces a pure-Z rank-one test
with a zero coefficient on the singleton. Its known support is at
most labels6 and10, so total support ≤4, contradicting native rank
three, support-four exclusion, and exhaustiveness of the two old
actual B stations (their owned solos are normalized away). -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native M3Conductor M3PlaneFilter
open scoped Matrix BigOperators
variable {K:Type*} [Field K]
variable {D:ExactTriangleChart K} {J:Finset (Fin 10)}
local notation "TFwd" => M3Foundation.TwoTriangle.forward
local notation "TRev" => M3Foundation.TwoTriangle.reverse

theorem dyad_line_mem {p q u v:Fin 2→K} (hu:u∈K∙p) (hv:v∈K∙q):
    Matrix.vecMulVec u v∈K∙Matrix.vecMulVec p q:=by
  obtain ⟨a,rfl⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hv
  refine Submodule.mem_span_singleton.mpr ⟨a*b,?_⟩
  ext i j;simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul] <;>ring

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J)

theorem doubleTop_line (x:G.E):
    M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) (G.physical x)∈
      K∙Matrix.vecMulVec G.p G.q:=by
  have h:=D.normalized_doubleTop x.val
  change _=M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) (G.physical x) at h
  rw [←h]
  apply Submodule.sum_mem
  intro i hi
  by_cases hj:i∈J
  · exact Submodule.smul_mem _ _ (dyad_line_mem (G.topU i hj) (G.topW i hj))
  · rw [G.coeff_outside_zero x i hj,zero_smul]
    exact Submodule.zero_mem _

theorem pureZ_doubleTop_zero (hX:∃x:G.E,(G.physical x) 1 0≠0)
    (x:G.E) (hx:G.physical x=dyad ![G.θ 0,0,G.θ 1] ![0,-G.η 0,G.η 1]):
    M3Foundation.TwoTriangle.doubleTop (D.C.x 1) (D.C.x 5) (G.physical x)=0:=by
  obtain ⟨hp,hq⟩:=G.top_first_both_nonzero hX
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (G.doubleTop_line x)
  have he:=congrFun (congrFun hc (0:Fin 2)) (0:Fin 2)
  rw [hx] at he
  have hz:c*G.p 0*G.q 0=0:=by
    simpa [Matrix.vecMulVec_apply,Matrix.smul_apply,smul_eq_mul,
      M3Foundation.TwoTriangle.doubleTop,dyad,mul_assoc] using he
  have hc0:c=0:=(mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hq)).resolve_right hp
  rw [←hc,hc0,zero_smul]

theorem pureZ_params (hX:∃x:G.E,(G.physical x) 1 0≠0)
    (x:G.E) (hx:G.physical x=dyad ![G.θ 0,0,G.θ 1] ![0,-G.η 0,G.η 1]):
    G.η 0*(G.θ 0+D.C.x 1*G.θ 1)=0∧G.θ 0*(G.η 0-D.C.x 5*G.η 1)=0:=by
  have h:=G.pureZ_doubleTop_zero hX x hx
  have hM:dyad ![G.θ 0,0,G.θ 1] ![0,-G.η 0,G.η 1]=planeMatrix G.θ G.η ![0,0,0,1]:=by
    ext i j;fin_cases i <;>fin_cases j <;>simp [dyad,planeMatrix] <;>ring
  rw [hx,hM,doubleTop_planeMatrix] at h
  have hP:=congrFun (congrFun h (0:Fin 2)) (1:Fin 2)
  have hQ:=congrFun (congrFun h (1:Fin 2)) (0:Fin 2)
  exact ⟨by simpa using hP,by simpa using hQ⟩

end VFullactiveGroup

theorem pureZ_known_raw_zero (C:RawChart K) (θ η:Fin 2→K)
    (hP:η 0*(θ 0+C.x 1*θ 1)=0) (hQ:θ 0*(η 0-C.x 5*η 1)=0)
    (i:Fin 11) (h6:i≠6) (h7:i≠7) (h8:i≠8) (h10:i≠10):
    M3Foundation.TwoTriangle.beta (dyad ![θ 0,0,θ 1] ![0,-η 0,η 1]) (C.V i)=0:=by
  fin_cases i
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
    linear_combination -hP
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
    linear_combination -hQ
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
  · exact False.elim (h6 rfl)
  · exact False.elim (h7 rfl)
  · exact False.elim (h8 rfl)
  · simp [M3Foundation.TwoTriangle.beta,M3Foundation.TwoTriangle.ev,Matrix.transpose_apply,
      M3Foundation.TwoTriangle.Chart.V,M3Foundation.TwoTriangle.dyad,dyad,Matrix.vecMulVec_apply,M3Foundation.TwoTriangle.e0,
      M3Foundation.TwoTriangle.e1,M3Foundation.TwoTriangle.e2,M3Foundation.TwoTriangle.hh,dyad,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
  · exact False.elim (h10 rfl)

namespace VFullactiveGroup
variable (G:VFullactiveGroup D J) [IsAlgClosed K]

set_option maxHeartbeats 600000 in
theorem X_nonzero_group_le_two (hJ:J.Nonempty) (hX:∃x:G.E,(G.physical x) 1 0≠0):J.card≤2:=by
  classical
  have he:=G.X_nonzero_case hJ hX
  by_contra hn
  have hcard:J.card=3:=by omega
  obtain ⟨x,hx0,hx⟩:=he.2 hcard
  have hX0:(G.physical x) 1 0=0:=by rw [hx];simp [dyad]
  obtain ⟨i,hi⟩:=G.triple_X_zero_coeff hcard hX x hX0
  obtain ⟨hP,hQ⟩:=G.pureZ_params hX x hx
  let T:=(D.C.extend D.R).rotate.rotate
  let a:Vec3 K:=![G.θ 0,0,G.θ 1]
  let r:Vec3 K:=![0,-G.η 0,G.η 1]
  let B:=dyad a r
  let S:=activeSlice T B
  have hB:G.physical x=B:=hx
  have ha:a≠0:=by
    intro hz;apply G.θNZ;funext j;fin_cases j
    · simpa [a] using congrFun hz (0:Fin 3)
    · simpa [a] using congrFun hz (2:Fin 3)
  have hr:r≠0:=by
    intro hz;apply G.ηNZ;funext j;fin_cases j
    · have hh:=congrFun hz (1:Fin 3);simpa [r] using hh
    · simpa [r] using congrFun hz (2:Fin 3)
  have hs₇:(D.C.extend D.R).beta B (Sum.inl 7)=0:=by
    rw [←hB]
    exact LinearMap.mem_ker.mp x.val.property.1
  have hs₈:(D.C.extend D.R).beta B (Sum.inl 8)=0:=by
    rw [←hB]
    exact LinearMap.mem_ker.mp x.val.property.2
  let H:Finset TriangleSlots:=({Sum.inl 6,Sum.inl 10}:Finset TriangleSlots)∪
    ((J.erase i.val).image Sum.inr)
  have hle:S⊆H:=by
    intro j hj
    have hβ:T.gamma B j≠0:=by simpa [S,activeSlice] using hj
    rcases j with j|j
    · by_cases h6:j=6
      · subst j;simp [H]
      · by_cases h10:j=10
        · subst j;simp [H]
        · exfalso
          by_cases h7:j=7
          · subst j;exact hβ hs₇
          · by_cases h8:j=8
            · subst j;exact hβ hs₈
            · apply hβ
              change (D.C.extend D.R).beta B (Sum.inl j)=0
              rw [←raw_beta_eq (D.C.extend D.R) B (Sum.inl j)]
              exact pureZ_known_raw_zero D.C G.θ G.η hP hQ j h6 h7 h8 h10
    · have hjJ:j∈J:=by
        by_contra hh
        apply hβ
        change D.R.beta B j=0
        rw [←hB]
        exact G.coeff_outside_zero x j hh
      have hji:j≠i.val:=by
        intro he;subst j
        apply hβ
        change D.R.beta B i.val=0
        rw [←hB]
        exact hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,hjJ⟩,rfl⟩)
  have hH:H.card≤4:=by
    have hh:=Finset.card_union_le ({Sum.inl 6,Sum.inl 10}:Finset TriangleSlots) ((J.erase i.val).image Sum.inr)
    have hIm:=Finset.card_image_le (s:=J.erase i.val) (f:=@Sum.inr (Fin 11) (Fin 10))
    have hEr: (J.erase i.val).card=2:=by rw [Finset.card_erase_of_mem i.property,hcard]
    have hTwo:({Sum.inl 6,Sum.inl 10}:Finset TriangleSlots).card=2:=by decide
    change H.card≤_ at hh
    omega
  have hS4:S.card≤4:=(Finset.card_le_card hle).trans hH
  have hS3:3≤S.card:=by
    change 3≤(activeSlice (D.C.extend D.R).rotate.rotate (Matrix.vecMulVec a r)).card
    exact rankOne_support_mass D.exact.rotate.rotate a r ha hr
  have hI:Fintype.card TriangleSlots≤21:=by decide
  have hfour:S.card≠4:=noSupportFour_of_pointCapacity D.exact.rotate.rotate (by simp)
    (exact_point_capacity3 D.exact.rotate.rotate hI) (exact_point_capacity3 D.exact.rotate.rotate.reverse.rotate hI)
    a r ha hr
  have hthree:S.card=3:=by omega
  have haS:CAtom T S:=⟨hthree,a,r,ha,hr,rfl⟩
  obtain ⟨j,hj⟩:=D.coverB S haS
  fin_cases j
  · have hm:Sum.inl (7:Fin 11)∈S:=by rw [hj];decide
    have he: T.gamma B (Sum.inl (7:Fin 11))≠0:=by simpa [S,activeSlice] using hm
    exact he hs₇
  · have hm:Sum.inl (8:Fin 11)∈S:=by rw [hj];decide
    have he: T.gamma B (Sum.inl (8:Fin 11))≠0:=by simpa [S,activeSlice] using hm
    exact he hs₈

end VFullactiveGroup
#print axioms VFullactiveGroup.X_nonzero_group_le_two
end M3TwoTriangle
