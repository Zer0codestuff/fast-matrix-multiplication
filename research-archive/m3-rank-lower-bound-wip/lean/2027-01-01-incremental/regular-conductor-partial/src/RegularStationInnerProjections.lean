import RegularStationResponsePlane
/-! The three literal station inner directions project to three
nonzero pairwise distinct points of Q/Kη, by the existing finite
inactive-column generic condition, not a moving coefficient choice. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem literal_station_pair_column_span {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (i j:I) (s d0 d1:Fin 3→K) (hs:s≠0)
    (hi:T.V i=Matrix.vecMulVec d0 s) (hj:T.V j=Matrix.vecMulVec d1 s) :
    inactiveVColumns T.V {i,j}=(K∙d0)⊔(K∙d1):=by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨k,hk⟩,q⟩,rfl⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · change (fun p=>T.V k p q)∈(K∙d0)⊔(K∙d1)
      rw [hi]
      apply (show K∙d0≤(K∙d0)⊔(K∙d1) from le_sup_left)
      exact Submodule.mem_span_singleton.mpr ⟨s q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
    · have he:k=j:=Finset.mem_singleton.mp hk
      subst k
      change (fun p=>T.V j p q)∈(K∙d0)⊔(K∙d1)
      rw [hj]
      apply (show K∙d1≤(K∙d0)⊔(K∙d1) from le_sup_right)
      exact Submodule.mem_span_singleton.mpr ⟨s q,by funext p;simp [Matrix.vecMulVec_apply,mul_comm]⟩
  · apply sup_le
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hs
      let H:=inactiveVColumns T.V {i,j}
      have hh:(fun p=>T.V i p q)∈H:=Submodule.subset_span ⟨(⟨i,by simp⟩,q),rfl⟩
      rw [hi,show (fun p=>Matrix.vecMulVec d0 s p q)=s q•d0 by funext p;simp [Matrix.vecMulVec_apply,mul_comm]] at hh
      have he:=H.smul_mem (s q)⁻¹ hh
      rwa [smul_smul,inv_mul_cancel₀ hq,one_smul] at he
    · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      obtain ⟨q,hq⟩:=M3Pointcap.exists_nonzero_coord hs
      let H:=inactiveVColumns T.V {i,j}
      have hh:(fun p=>T.V j p q)∈H:=Submodule.subset_span ⟨(⟨j,by simp⟩,q),rfl⟩
      rw [hj,show (fun p=>Matrix.vecMulVec d1 s p q)=s q•d1 by funext p;simp [Matrix.vecMulVec_apply,mul_comm]] at hh
      have he:=H.smul_mem (s q)⁻¹ hh
      rwa [smul_smul,inv_mul_cancel₀ hq,one_smul] at he

theorem station_inner_pair_avoidance {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}
    (eta:Fin 3→K) (hgen:InactiveColumnGeneric T.V eta) (i j:I) (s d0 d1:Fin 3→K) (hs:s≠0)
    (hi:T.V i=Matrix.vecMulVec d0 s) (hj:T.V j=Matrix.vecMulVec d1 s) : eta∉(K∙d0)⊔(K∙d1):=by
  rw [←literal_station_pair_column_span i j s d0 d1 hs hi hj]
  apply hgen
  rw [literal_station_pair_column_span i j s d0 d1 hs hi hj]
  intro hz
  have hd:=Submodule.finrank_sup_add_finrank_inf_eq (K∙d0) (K∙d1)
  rw [hz,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hd
  have h0:Module.finrank K (K∙d0)≤1:=(finrank_span_le_card _).trans (by simp)
  have h1:Module.finrank K (K∙d1)≤1:=(finrank_span_le_card _).trans (by simp)
  omega

theorem RegularResponseRows.station_projective_directions
    {T : MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} {h : T.BrentExact}
    {eta : Fin 3→K} {z : T.secondZ eta} {A B : Matrix (Fin 3) (Fin 3) K}
    (c : RegularResponseRows h eta z A B) (heta:eta≠0) (hgen:InactiveColumnGeneric T.V eta)
    (a s:Fin 3→K) (hs:s≠0)
    (b d: (activeSlice T (Matrix.vecMulVec a s))→Fin 3→K)
    (hV:∀ j:(activeSlice T (Matrix.vecMulVec a s)),T.V j.val=Matrix.vecMulVec (d j) s)
    (hrecip:∀ i j:(activeSlice T (Matrix.vecMulVec a s)),T.gamma (Matrix.vecMulVec a s) i.val*dotProduct (d i) (b j)=if i=j then 1 else 0) :
    (∀ i,c.project (d i)≠0)∧∀ i j,i≠j→c.project (d i)∉K∙c.project (d j):=by
  classical
  have hdnz (i:(activeSlice T (Matrix.vecMulVec a s))):d i≠0:=by
    intro hz;have he:=hrecip i i;rw [hz,zero_dotProduct,mul_zero,if_pos rfl] at he;exact zero_ne_one he
  have hdpair (i j:(activeSlice T (Matrix.vecMulVec a s))) (hij:i≠j):d i∉K∙d j:=by
    intro hh
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
    have he:=hrecip i i
    have hz:=hrecip j i
    rw [if_neg hij.symm] at hz
    have hγ:T.gamma (Matrix.vecMulVec a s) j.val≠0:=by simpa [activeSlice] using j.property
    have hd0:dotProduct (d j) (b i)=0:=(mul_eq_zero.mp hz).resolve_left hγ
    rw [←ht,smul_dotProduct,hd0,smul_zero,mul_zero,if_pos rfl] at he
    exact zero_ne_one he
  have hav (i j:(activeSlice T (Matrix.vecMulVec a s))):eta∉(K∙d i)⊔(K∙d j):=
    station_inner_pair_avoidance eta hgen i.val j.val s (d i) (d j) hs (hV i) (hV j)
  refine ⟨?_,fun i j hij hp=>hdpair i j hij (c.projective_lift_of_avoidance heta _ _ (hav i j) hp)⟩
  intro i hz
  have hh:d i∈c.project.ker:=hz
  rw [c.project_ker heta] at hh
  obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp hh
  have ht0:t≠0:=by intro he;rw [he,zero_smul] at ht;exact hdnz i ht.symm
  apply hav i i
  rw [sup_idem]
  exact Submodule.mem_span_singleton.mpr ⟨t⁻¹,by rw [←ht,smul_smul,inv_mul_cancel₀ ht0,one_smul]⟩

#print axioms RegularResponseRows.station_projective_directions
end M3Atoms
