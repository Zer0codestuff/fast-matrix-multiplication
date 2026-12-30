import NativeRankOneExchangeGeometry
import NativePointbankMass
/-! Partition literal coordinate directions by one common physical
factor. Every active label belongs to a unique class, and native
point-bank mass sums to the dimension times the inner width. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation
variable {K P Q S I : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Nonempty Q]
variable {T:MatrixTape K P Q S I} {G:Finset I}
variable {E:Submodule K (Matrix P S K)} {d:ℕ}

theorem native_rankOne_partition_mass
    (h:T.BrentExact) (hE:supported T G E)
    (b:LiteralTestBasis T G E d) (a:Fin d→P→K) (r:Fin d→S→K)
    (ha:∀ i,a i≠0) (hr:∀ i,r i≠0)
    (hOuter:∀ i,(b.test i).val=Matrix.vecMulVec (a i) (r i))
    {Z:Type*} (key:Fin d→Z)
    (hcross:∀ i j,LiteralAdj b i j→key i=key j)
    (hclass:∀ i, (∀ j,key i=key j→K∙a i=K∙a j) ∨ (∀ j,key i=key j→K∙r i=K∙r j)) :
    Fintype.card Q*d≤G.card := by
  classical
  let keys:=Finset.univ.image key
  let J (z:Z):Finset (Fin d):=Finset.univ.filter (fun i=>key i=z)
  let L (z:Z):Finset I:=G.filter (fun l=>∃ i∈J z,T.gamma (b.test i).val l≠0)
  have hmass (z:Z) (hz:z∈keys) : Fintype.card Q*(J z).card≤(L z).card := by
    obtain ⟨i,hi,hei⟩:=Finset.mem_image.mp hz
    have hiJ : i∈J z:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hei⟩
    let F:=b.cut (J z)
    have hFdim : Module.finrank K F=(J z).card:=b.cut_dim (J z)
    have hFsup : supported T (L z) F := by
      intro C hC l hl
      obtain ⟨v,hv,rfl⟩:=Submodule.mem_map.mp hC
      by_cases hg:l∈G
      · have hann : ∀ j∈J z,T.gamma (b.test j).val l=0 := by
          intro j hj
          by_contra hn
          exact hl (Finset.mem_filter.mpr ⟨hg,⟨j,hj,hn⟩⟩)
        have hle : Submodule.span K (Set.range fun j:↥(J z)=>b.test j.val)≤
          (coeffForm T E l).ker := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j,rfl⟩
          exact LinearMap.mem_ker.mpr (hann j.val j.property)
        exact LinearMap.mem_ker.mp (hle hv)
      · exact hE v.val v.property l hg
    have hkeys (j:Fin d) (hj:j∈J z):key i=key j:=hei.trans (Finset.mem_filter.mp hj).2.symm
    rcases hclass i with hc|hs
    · have hcol : F≤columnBank (K∙a i) := by
        apply Submodule.map_le_iff_le_comap.mpr
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change (b.test j.val).val∈columnBank (K∙a i)
        rw [hc j.val (hkeys j.val j.property),hOuter]
        intro p
        exact Submodule.mem_span_singleton.mpr ⟨r j.val p,by funext k; change r j.val p*a j.val k=a j.val k*r j.val p; ring⟩
      have hh:=native_common_column_support h (L z) F hFsup (a i) (ha i) hcol
      rwa [hFdim] at hh
    · have hrow : F≤rowOnlyBank (P:=P) (K∙r i) := by
        apply Submodule.map_le_iff_le_comap.mpr
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        change (b.test j.val).val∈rowOnlyBank (P:=P) (K∙r i)
        rw [hs j.val (hkeys j.val j.property),hOuter]
        intro p
        exact Submodule.mem_span_singleton.mpr ⟨a j.val p,rfl⟩
      have hh:=native_common_row_support h (L z) F hFsup (r i) (hr i) (fun C hC=>hrow hC)
      rwa [hFdim] at hh
  have hJdisj : (keys:Set Z).PairwiseDisjoint J := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hxy ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have hLdisj : (keys:Set Z).PairwiseDisjoint L := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro l hl hm
    obtain ⟨hlG,i,hi,hn⟩ := Finset.mem_filter.mp hl
    obtain ⟨_,j,hj,hn'⟩ := Finset.mem_filter.mp hm
    have he:=hcross i j ⟨l,hlG,hn,hn'⟩
    exact hxy ((Finset.mem_filter.mp hi).2.symm.trans (he.trans (Finset.mem_filter.mp hj).2))
  have hJcover : keys.biUnion J=Finset.univ := by
    ext i
    constructor
    · intro hi
      exact Finset.mem_univ _
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨key i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,
        Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have hLcover:keys.biUnion L⊆G := by
    intro l hl
    obtain ⟨z,hz,hlz⟩:=Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp hlz).1
  have hJsum:=Finset.card_biUnion hJdisj
  have hLsum:=Finset.card_biUnion hLdisj
  have hs:=Finset.sum_le_sum hmass
  rw [← Finset.mul_sum,← hJsum,hJcover,Finset.card_univ,Fintype.card_fin,← hLsum] at hs
  exact hs.trans (Finset.card_le_card hLcover)

#print axioms native_rankOne_partition_mass
end M3Native
