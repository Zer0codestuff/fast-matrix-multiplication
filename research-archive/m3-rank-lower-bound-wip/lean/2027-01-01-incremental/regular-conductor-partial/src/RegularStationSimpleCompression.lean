import RegularSimpleHeldSubtotal
import ReleaseAtom
/-! Compressing one simple group subtotal outside the old station
preserves every existing atom. The resulting tester supported on
five omitted labels plus one new slot contradicts the exact
station-supported-six theorem. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K I:Type*} [Field K] [IsAlgClosed K] [Infinite K] [Fintype I] [DecidableEq I]

theorem singleton_atom_support_unique
    (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I) (hAtoms:(cAtoms T).card≤1)
    {J H:Finset I} (hJ:CAtom T J) (hH:CAtom T H):J=H:=by
  classical
  by_contra hn
  have hsub:({J,H}:Finset (Finset I))⊆cAtoms T:=by
    intro G hG
    rcases Finset.mem_insert.mp hG with h|h
    · simpa [h] using hJ
    · simpa [Finset.mem_singleton.mp h] using hH
  have hc:=Finset.card_le_card hsub
  simp [hn] at hc
  omega

theorem station_simple_group_compression_impossible
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hm:AtomMaximal T) (hi:Fintype.card I≤21)
    (hAtoms:(cAtoms T).card≤1) (a s:Fin 3→K) (ha:a≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a s)).card=3)
    (H:Finset I) (hH:H.card≤5) (hJ:activeSlice T (Matrix.vecMulVec a s)⊆H)
    (C:Matrix (Fin 3) (Fin 3) K) (hC:C∉K∙Matrix.vecMulVec a s)
    (j:I) (hj:j∉H) (hj0:T.gamma C j≠0)
    (hRank:Module.finrank K (nativeHeldSubtotal T (fun i=>if i∈H then 0 else T.gamma C i)).range≤1):False:=by
  classical
  let c:I→K:=fun i=>if i∈H then 0 else T.gamma C i
  obtain ⟨X,Y,hpair⟩:=rank_one_held_subtotal_simple T c hRank
  have hc:c j≠0:=by simpa [c,hj] using hj0
  let T':=T.exchange j c X Y
  have h':T'.BrentExact:=hm.1.exchange j c X Y hc hpair
  have hno:=noSupportFour_all_actual_fin3 h' hi
  let J:=activeSlice T (Matrix.vecMulVec a s)
  have hAtom:CAtom T J:=⟨h3,a,s,ha,hs,rfl⟩
  have hCsub:cAtoms T⊆cAtoms T':=by
    intro L hL
    rw [mem_cAtoms] at hL ⊢
    have he:=singleton_atom_support_unique T hAtoms hAtom hL
    exact same_atom_exchange T j c X Y L hL (fun hz=>hj (hJ (show j∈J by rw [he];exact hz)))
  have hAsub:cAtoms T.rotate⊆cAtoms T'.rotate:=by
    intro L hL
    rw [mem_cAtoms] at hL ⊢
    exact rotate_atom_exchange hm.1 (by simp) j c X Y hc hpair hno.2.1 L hL
  have hBsub:cAtoms T.rotate.rotate⊆cAtoms T'.rotate.rotate:=by
    intro L hL
    rw [mem_cAtoms] at hL ⊢
    exact rotate_rotate_atom_exchange hm.1 (by simp) j c X Y hc hpair hno.2.2 L hL
  have hCcard:=Finset.card_le_card hCsub
  have hAcard:=Finset.card_le_card hAsub
  have hBcard:=Finset.card_le_card hBsub
  have hMax:=hm.2 T' h'
  unfold atomCount at hMax
  have hAtoms':(cAtoms T').card≤1:=by omega
  have hJ':activeSlice T' (Matrix.vecMulVec a s)=J:=by
    have hz:T.gamma (Matrix.vecMulVec a s) j=0:=by
      by_contra hn
      exact hj (hJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    ext i
    simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [gamma_exchange_of_zero T j c X Y _ hz i]
    simp [J,activeSlice]
  have hS:(insert j H).card≤6:=by rw [Finset.card_insert_of_notMem hj];omega
  have hCs:∀ i∉insert j H,T'.gamma C i=0:=by
    intro i hi'
    have hne:i≠j:=fun he=>hi' (Finset.mem_insert.mpr (Or.inl he))
    have hn:i∉H:=fun he=>hi' (Finset.mem_insert.mpr (Or.inr he))
    change (T.exchange j c X Y).gamma C i=0
    rw [gamma_exchange_formula,if_neg hne]
    have hjc:c j=T.gamma C j:=by simp [c,hj]
    have hic:c i=T.gamma C i:=by simp [c,hn]
    rw [hjc,hic,div_mul_cancel₀ _ hj0,sub_self]
  apply hC
  exact station_supported_six_proportional h' hi hAtoms' a s ha hs (by rwa [hJ']) (insert j H) hS
    (by rw [hJ'];exact hJ.trans (Finset.subset_insert _ _)) C hCs

#print axioms station_simple_group_compression_impossible
end M3Atoms
