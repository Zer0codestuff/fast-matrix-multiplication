import OddFrameOldCCount

/-! Unique repeated reciprocal normal pair forces the zero-class
literal matrix to have its entire rowspace in that common normal
line. This is the final linear algebra used by both remaining
old-C-extra patterns. -/
open scoped Matrix BigOperators
namespace M3Odd222
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233 M3SharpPlane M3Low223
variable {K:Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
local notation "V" => (Fin 3→K)
local notation "M" => Matrix (Fin 3) (Fin 3) K
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)

set_option maxHeartbeats 800000 in
theorem frame_relation_line_image666 (w b:Fin 4→V)
    (hW:Submodule.span K (Set.range w)=⊤)
    (hB:Module.finrank K (Submodule.span K (Set.range b))=3)
    (c:Fin 4→K) (hc:∀j,c j≠0) (hrel:∑j:Fin 4,c j•w j=0)
    (i j:Fin 4) (hij:i≠j) (hBij:b j∈K∙b i)
    (f:V→ₗ[K] V) (hf:∀k,f (w k)∈K∙b k):
    ∀v,f v∈K∙b i:=by
  classical
  obtain ⟨lam,hlam⟩:=Submodule.mem_span_singleton.mp hBij
  choose d hd using fun k=>Submodule.mem_span_singleton.mp (hf k)
  let z:Fin 4→K:=fun k=>c k*d k
  have hsum:∑k:Fin 4,z k•b k=0:=by
    have he:=congrArg f hrel
    rw [map_sum,map_zero] at he
    simp_rw [map_smul,←hd,smul_smul] at he
    exact he
  let S:Finset (Fin 4):=Finset.univ.erase j
  have hiS:i∈S:=Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩
  have he:=Finset.sum_erase_add (Finset.univ:Finset (Fin 4)) (fun k=>z k•b k) (Finset.mem_univ j)
  rw [hsum,←hlam,smul_smul] at he
  change (∑k∈S,z k•b k)+(z j*lam)•b i=0 at he
  let t:Fin 4→K:=fun k=>z k+if k=i then z j*lam else 0
  have hsum':∑k∈S,t k•b k=0:=by
    have he':∑k∈S,(if k=i then z j*lam else 0)•b k=(z j*lam)•b i:=by
      rw [Finset.sum_eq_single i (by intro k hk hne;simp [hne]) (by intro hn;exact False.elim (hn hiS))]
      simp
    simp_rw [t,add_smul]
    rw [Finset.sum_add_distrib,he']
    exact he
  have hLI:=normals_delete_independent666 b hB j i hij.symm hBij
  have hsub:∑k:{k:Fin 4 // k≠j},t k.val•b k.val=0:=by
    have hh:=Finset.sum_subtype S (p:=fun k=>k≠j) (F:=inferInstance) (fun k=>by simp [S]) (fun k=>t k•b k)
    exact hh.symm.trans hsum'
  have hzero:=Fintype.linearIndependent_iff.mp hLI (fun k=>t k.val) hsub
  have hw (k:Fin 4):f (w k)∈K∙b i:=by
    by_cases hki:k=i
    · subst k
      exact hf i
    · by_cases hkj:k=j
      · subst k
        rw [←hd j,←hlam,smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · have ht:t k=0:=hzero ⟨k,hkj⟩
        have hz:z k=0:=by simpa [t,hki] using ht
        have hd0:d k=0:=(mul_eq_zero.mp hz).resolve_left (hc k)
        rw [←hd k,hd0,zero_smul]
        exact Submodule.zero_mem _
  have hsubW:Submodule.span K (Set.range w)≤(K∙b i).comap f:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact hw k
  rw [hW] at hsubW
  exact fun v=>hsubW (Submodule.mem_top : v∈(⊤:Submodule K V))

namespace FourRows666

theorem frame_w_span_top666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (R:NormalOdd666 K) (hT:T=R.T)
    (hr:r≠0) (hplane:∀i∈I₀,wRow T r i=0) (hB:∀j,oddSetsB j⊆I₀)
    (hZ:D.Z.card=1):Submodule.span K (Set.range F.w)=⊤:=by
  classical
  have hli:=F.triple_rows_independent666 R hT hr hplane hB hZ 0
  have hdim:=finrank_span_eq_card hli
  have hsub:Submodule.span K (Set.range (fun j:{j:Fin 4 // j≠0}=>F.w j.val))≤Submodule.span K (Set.range F.w):=by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j.val,rfl⟩
  have hd:=Submodule.finrank_mono hsub
  rw [hdim,show Fintype.card {j:Fin 4 // j≠0}=3 from by decide] at hd
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  exact hd

theorem zero_class_row666 {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 21)} {r:V} {I₀:Finset (Fin 21)}
    {D:M3Odd222.StationaryEightData (K:=K) T r (Finset.univ\I₀)} (F:M3Odd222.FourRows666 (K:=K) D)
     (R:NormalOdd666 K) (hT:T=R.T)
    (hr:r≠0) (hplane:∀i∈I₀,wRow T r i=0) (hB:∀j,oddSetsB j⊆I₀) (hZ:D.Z.card=1)
    (i j:Fin 4) (hij:i≠j) (hprop:F.b j∈K∙F.b i)
    (z:Fin 21) (hz:z∈D.Z):T.U z∈rowOnlyBank (K∙F.b i):=by
  classical
  have hW:=F.frame_w_span_top666 R hT hr hplane hB hZ
  have hBspan:=F.normals_span_three666 (hT.symm ▸ R.exact) hr hplane
  obtain ⟨c,hc,hrel⟩:=F.four_row_relation666 R hT hr hplane hB hZ
  let f : V →ₗ[K] V :=
    { toFun := fun v => Matrix.vecMul v (T.U z)
      map_add' := fun v u => Matrix.add_vecMul (T.U z) v u
      map_smul' := fun s v => Matrix.smul_vecMul s v (T.U z) }
  let zz:{i // i∈Finset.univ\I₀}:=⟨z,D.Zsub hz⟩
  have htag:D.τ zz=D.fresh:=(groupLabels_mem_iff _ D.τ D.fresh zz).mp (D.Ztag.symm ▸ hz)
  have hf (k:Fin 4):f (F.w k)∈K∙F.b k:=F.outsideLine k zz
    (fun he=>(Finset.mem_erase.mp (F.enum k).property).1 (he.symm.trans htag))
  have hAll:=frame_relation_line_image666 F.w F.b hW hBspan c hc hrel i j hij hprop f hf
  intro p
  have hh:=hAll (basisE p)
  change Matrix.vecMul (basisE p) (T.U z)∈K∙F.b i at hh
  rw [frame_row_eval] at hh
  exact hh

end FourRows666

#print axioms frame_relation_line_image666
#print axioms FourRows666.frame_w_span_top666
#print axioms FourRows666.zero_class_row666
end M3Odd222
