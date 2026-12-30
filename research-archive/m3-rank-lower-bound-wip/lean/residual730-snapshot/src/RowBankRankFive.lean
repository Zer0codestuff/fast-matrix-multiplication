import NativeFourMixed
import Mathlib.Tactic.LinearCombination
import AtomReciprocity
/-! Full native rowbank plus two dyads in a fixed rowplane and a third
dyad crossing it has dimension at least five, in either position of
the native row direction. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms
variable {K P S:Type*} [Field K] [IsAlgClosed K] [Fintype P] [Fintype S]

theorem dyad_rowbank_iff730 (H:Submodule K (S→K)) (u:P→K) (s:S→K) (hu:u≠0):
    Matrix.vecMulVec u s∈rowOnlyBank (P:=P) H ↔ s∈H:=by
  constructor
  · intro hm
    obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hu
    apply (Submodule.smul_mem_iff _ hp).mp
    exact hm p
  · intro hs p
    exact H.smul_mem _ hs

theorem rowbank_plane_pair_cross_rank (E:Submodule K (Matrix P S K))
    (r s t x:S→K) (u v:P→K)
    (hr:r≠0) (hu:u≠0) (hv:v≠0) (hp:Fintype.card P=3)
    (hst:LinearIndependent K (![s,t]:Fin 2→S→K))
    (hx:x∉Submodule.span K (Set.range (![s,t]:Fin 2→S→K)))
    (hE:rowOnlyBank (K∙r)≤E)
    (hM1:Matrix.vecMulVec u s∈E) (hM2:Matrix.vecMulVec u t∈E)
    (hM3:Matrix.vecMulVec v x∈E) :
    5≤Module.finrank K E:=by
  classical
  let H:=Submodule.span K (Set.range (![s,t]:Fin 2→S→K))
  let R:=rowOnlyBank (P:=P) (K∙r)
  let A:=Matrix.vecMulVec u s
  let B:=Matrix.vecMulVec u t
  let C:=Matrix.vecMulVec v x
  have hs:s∈H:=Submodule.subset_span ⟨0,rfl⟩
  have ht:t∈H:=Submodule.subset_span ⟨1,rfl⟩
  have hHd:Module.finrank K H=2:=by
    change Module.finrank K (Submodule.span K (Set.range (![s,t]:Fin 2→S→K)))=2
    rw [finrank_span_eq_card hst,Fintype.card_fin]
  have hRd:Module.finrank K R=3:=by
    change Module.finrank K (rowOnlyBank (P:=P) (K∙r))=3
    rw [rowOnlyBank_finrank,finrank_span_singleton hr,hp,mul_one]
  have hRank (A B:Matrix P S K) (hA:A∈E) (hB:B∈E)
      (ha:A∉R) (hb:B∉R⊔K∙A):5≤Module.finrank K E:=by
    have hdim1:=Submodule.finrank_sup_span_singleton ha
    have hdim2:=Submodule.finrank_sup_span_singleton hb
    have hle:R⊔K∙A⊔K∙B≤E:=sup_le
      (sup_le hE ((Submodule.span_singleton_le_iff_mem _ _).mpr hA))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hB)
    have hh:=Submodule.finrank_mono hle
    rw [hdim2,hdim1,hRd] at hh
    exact hh
  by_cases hrH:r∈H
  · have hnot:A∉R∨B∉R:=by
      by_contra hn
      push_neg at hn
      have hs':s∈K∙r:=(dyad_rowbank_iff730 _ _ _ hu).mp hn.1
      have ht':t∈K∙r:=(dyad_rowbank_iff730 _ _ _ hu).mp hn.2
      have hle:H≤K∙r:=by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        fin_cases i <;> assumption
      have hh:=Submodule.finrank_mono hle
      rw [hHd,finrank_span_singleton hr] at hh
      omega
    have hRH:R≤rowOnlyBank H:=by
      intro M hM j
      exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hrH) (hM j)
    have hAH:A∈rowOnlyBank H:=(dyad_rowbank_iff730 H u s hu).mpr hs
    have hBH:B∈rowOnlyBank H:=(dyad_rowbank_iff730 H u t hu).mpr ht
    have hCH:C∉rowOnlyBank H:=fun hh=>hx ((dyad_rowbank_iff730 H v x hv).mp hh)
    rcases hnot with hn|hn
    · exact hRank A C hM1 hM3 hn (fun hh=>hCH (sup_le hRH ((Submodule.span_singleton_le_iff_mem _ _).mpr hAH) hh))
    · exact hRank B C hM2 hM3 hn (fun hh=>hCH (sup_le hRH ((Submodule.span_singleton_le_iff_mem _ _).mpr hBH) hh))
  · have hd:Disjoint H (K∙r):=Submodule.disjoint_span_singleton_of_notMem hrH
    have hs0:s≠0:=by
      have he:=hst.ne_zero 0
      simpa using he
    have hAout:A∉R:=by
      intro hm
      exact hs0 (Submodule.disjoint_def.mp hd _ hs ((dyad_rowbank_iff730 _ _ _ hu).mp hm))
    apply hRank A B hM1 hM2 hAout
    intro hm
    obtain ⟨U,hU,V,hV,hUV⟩:=Submodule.mem_sup.mp hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hV
    have he:U=Matrix.vecMulVec u (t-c • s):=by
      rw [←hc] at hUV
      ext i j
      have hh:=congrFun (congrFun hUV i) j
      simp only [A,B,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul] at hh
      change U i j=u i*(t j-c*s j)
      linear_combination hh
    rw [he] at hU
    have htcs:t-c • s∈K∙r:=(dyad_rowbank_iff730 _ _ _ hu).mp hU
    have hz:t-c • s=0:=Submodule.disjoint_def.mp hd _
      (H.sub_mem ht (H.smul_mem c hs)) htcs
    have he':t=c • s:=sub_eq_zero.mp hz
    have hli:=linearIndependent_fin2.mp hst
    -- use the explicit two-column dependence, valid when c=0 too
    have hdep : ∑ i:Fin 2,(![-c,1]:Fin 2→K) i • (![s,t]:Fin 2→S→K) i=0:=by
      rw [Fin.sum_univ_two]
      simp [he',neg_smul]
    have hcoef:(![-c,1]:Fin 2→K) 1=0:=(Fintype.linearIndependent_iff.mp hst) _ hdep 1
    simpa using hcoef

#print axioms dyad_rowbank_iff730
#print axioms rowbank_plane_pair_cross_rank
end M3Low223
