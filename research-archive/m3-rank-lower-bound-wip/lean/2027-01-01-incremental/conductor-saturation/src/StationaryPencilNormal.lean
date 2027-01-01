import PartialPairRankOne
/-! Unique rank-one ray in a two-dimensional row-pencil with
aggregate dimension two has triangular normal form. All-characteristic
proof using only a two-vector span, no determinant/root argument. -/
namespace M3Foundation
open Module
variable {K:Type*} [Field K]

def RankOneRowPair (w:RowVector K×RowVector K) : Prop :=
  w.1=0∨∃ c:K,w.2=c•w.1

theorem pair_rankone_of_dependent (r s:RowVector K) (h:¬LinearIndependent K (![r,s]:Fin 2→RowVector K)) : RankOneRowPair (r,s) := by
  by_cases hr:r=0
  · exact Or.inl hr
  · right
    rw [LinearIndependent.pair_iff' hr] at h
    push_neg at h
    obtain ⟨c,hc⟩:=h
    exact ⟨c,hc.symm⟩

theorem span_two_of_independent_in_plane (H:Submodule K (RowVector K)) (hH:Module.finrank K H≤2)
    (s t:RowVector K) (hs:s∈H) (ht:t∈H) (hs0:s≠0) (ht0:t∉K∙s) :
    ∀ x∈H,∃ a b:K,x=a•s+b•t := by
  let L:=K∙s
  let M:=L⊔K∙t
  have hM:Module.finrank K M=2:=by
    change Module.finrank K (L⊔K∙t : Submodule K (RowVector K))=2
    rw [Submodule.finrank_sup_span_singleton ht0,show Module.finrank K L=1 from finrank_span_singleton hs0]
  have he:M=H:=Submodule.eq_of_le_of_finrank_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hs)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ht)) (by omega)
  intro x hx
  rw [←he] at hx
  obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp hx
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hv
  exact ⟨a,b,by rw [ha,hb,huv]⟩

theorem unique_rankone_pencil_triangular
    (L:Submodule K (RowVector K×RowVector K)) (hL:Module.finrank K L=2)
    (hS:Module.finrank K (rowPairAggregate L)=2) (s:RowVector K) (hs:s≠0) (c:K)
    (hstat:(s,c•s)∈L)
    (huniq:∀ w∈L,RankOneRowPair w→w∈K∙(s,c•s)) :
    ∃ t:RowVector K,t∉K∙s ∧ (t,c•t+s)∈L ∧
      ∀ w∈L,∃ a b:K,w=a•(s,c•s)+b•(t,c•t+s) := by
  classical
  let S:=rowPairAggregate L
  let w0:RowVector K×RowVector K:=(s,c•s)
  have hw0:w0≠0:=by intro he;exact hs (congrArg Prod.fst he)
  have hS0:s∈S:=rowPair_first_mem L w0 hstat
  obtain ⟨w,hw,hwn⟩:∃ w∈L,w∉K∙w0:=by
    by_contra! hbad
    have hh:=Submodule.finrank_mono (show L≤K∙w0 from hbad)
    rw [hL,finrank_span_singleton hw0] at hh
    omega
  let v:=w.2-c•w.1
  have hv:v∈S:=S.sub_mem (rowPair_second_mem L w hw) (S.smul_mem c (rowPair_first_mem L w hw))
  have hv0:v≠0:=by
    intro hz
    exact hwn (huniq w hw (Or.inr ⟨c,sub_eq_zero.mp hz⟩))
  have hvline:v∈K∙s:=by
    by_contra hn
    obtain ⟨a,b,hab⟩:=span_two_of_independent_in_plane S (by exact hS.le) s v hS0 hv hs hn
      w.1 (rowPair_first_mem L w hw)
    let x:=w-a•w0
    have hx:x∈L:=L.sub_mem hw (L.smul_mem a hstat)
    have hx1:x.1=b•v:=by change w.1-a•s=b•v;rw [hab,add_sub_cancel_left]
    have hx2:x.2=(c*b+1)•v := by
      change w.2-a•(c•s)=(c*b+1)•v
      calc
        _=v+c•w.1-a•(c•s):=by simp [v,sub_add_cancel]
        _=(c*b+1)•v:=by rw [hab,smul_add,smul_smul,smul_smul,smul_smul,add_smul,one_smul,mul_comm c a];abel
    have hxp:RankOneRowPair x:=by
      by_cases hb:b=0
      · exact Or.inl (by rw [hx1,hb,zero_smul])
      · refine Or.inr ⟨(c*b+1)/b,?_⟩
        rw [hx1,hx2,smul_smul,div_mul_cancel₀ _ hb]
    have hxl:=huniq x hx hxp
    apply hwn
    have hh:=Submodule.add_mem (K∙w0) hxl ((K∙w0).smul_mem a (Submodule.mem_span_singleton_self _))
    simpa [x] using hh
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hvline
  have hb0:b≠0:=by intro hz;rw [hz,zero_smul] at hb;exact hv0 hb.symm
  let t:=b⁻¹•w.1
  have hnorm:(t,c•t+s)=b⁻¹•w:=by
    apply Prod.ext
    · rfl
    · change c•(b⁻¹•w.1)+s=b⁻¹•w.2
      have hh:w.2=c•w.1+b•s:=by rw [hb];change w.2=c•w.1+(w.2-c•w.1);abel
      rw [hh,smul_add,smul_smul,smul_smul,smul_smul,inv_mul_cancel₀ hb0,one_smul,mul_comm c b⁻¹]
  have hnormL:(t,c•t+s)∈L:=by rw [hnorm];exact L.smul_mem b⁻¹ hw
  have ht:t∉K∙s:=by
    intro htl
    obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp htl
    have hp:RankOneRowPair (t,c•t+s):=by
      by_cases ha0:a=0
      · exact Or.inl (by change t=0;rw [←ha,ha0,zero_smul])
      · refine Or.inr ⟨(c*a+1)/a,?_⟩
        change c•t+s=((c*a+1)/a)•t
        rw [←ha,smul_smul,smul_smul,div_mul_cancel₀ _ ha0,add_smul,one_smul]
    have hm:=huniq _ hnormL hp
    rw [hnorm] at hm
    apply hwn
    have hh:=(K∙w0).smul_mem b hm
    rwa [smul_smul,mul_inv_cancel₀ hb0,one_smul] at hh
  refine ⟨t,ht,hnormL,?_⟩
  let U:=K∙w0
  let M:=U⊔K∙(t,c•t+s)
  have htn:(t,c•t+s)∉U:=by
    intro he
    obtain ⟨r,hr⟩:=Submodule.mem_span_singleton.mp he
    exact ht (Submodule.mem_span_singleton.mpr ⟨r,congrArg Prod.fst hr⟩)
  have hMd:Module.finrank K M=2:=by
    change Module.finrank K (U⊔K∙(t,c•t+s) : Submodule K (RowVector K×RowVector K))=2
    rw [Submodule.finrank_sup_span_singleton htn,show Module.finrank K U=1 from finrank_span_singleton hw0]
  have he:M=L:=Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hstat) ((Submodule.span_singleton_le_iff_mem _ _).mpr hnormL)) (by omega)
  intro x hx
  rw [←he] at hx
  obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp hx
  obtain ⟨a,ha⟩:=Submodule.mem_span_singleton.mp hu
  obtain ⟨b,hb⟩:=Submodule.mem_span_singleton.mp hv
  exact ⟨a,b,by rw [ha,hb,huv]⟩

#print axioms unique_rankone_pencil_triangular
end M3Foundation
