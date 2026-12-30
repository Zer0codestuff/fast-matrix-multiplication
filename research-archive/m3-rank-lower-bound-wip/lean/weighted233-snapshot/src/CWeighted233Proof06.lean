import CWeighted233Proof05
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Canonical source body: Weighted233NoDenseHelpers -/
/-! Pair-only labels cannot use a singleton at any occupied star
index. Both exceptional orientations also forbid singleton-pair
labels at index zero. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem singleton_missing_at_occupied (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (h s:Fin 3) (hu:singletonVec (C.uvec j) h) (hv:missingVec (C.vvec j) s)
    (hocc:(C.Uset h).Nonempty∨(C.Vset h).Nonempty):False:=by
  rcases hocc with ⟨k,hk⟩|⟨k,hk⟩
  · have hs: C.uStar k h:=(Finset.mem_filter.mp hk).2
    have he:=uStar_unique_singleton C hT ha ha1 k j h hs hu
    subst k
    exact hs.2 s hv.1
  · have hs: C.vStar k h:=(Finset.mem_filter.mp hk).2
    have hg:=singleton_pair_Bactive C hT ha ha1 hOld hNo j h s hu hv
    obtain ⟨r,hr,hn⟩:=vStar_mirror_nonempty C hT ha ha1 k h hs
    exact hn (singleton_Bactive_row_zero C hT ha ha1 j h hu hg r hr)

theorem missing_singleton_at_occupied (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (h s:Fin 3) (hu:missingVec (C.uvec j) s) (hv:singletonVec (C.vvec j) h)
    (hocc:(C.Uset h).Nonempty∨(C.Vset h).Nonempty):False:=by
  rcases hocc with ⟨k,hk⟩|⟨k,hk⟩
  · have hs: C.uStar k h:=(Finset.mem_filter.mp hk).2
    have hf:=pair_singleton_Cactive C hT ha ha1 hOld hNo j h s hu hv
    obtain ⟨r,hr,hn⟩:=uStar_primary_nonempty C hT ha ha1 k h hs
    exact hn (singleton_Cactive_row_zero C hT ha ha1 j h hv hf r hr)
  · have hs: C.vStar k h:=(Finset.mem_filter.mp hk).2
    have he:=vStar_unique_singleton C hT ha ha1 k j h hs hv
    subst k
    exact hs.1 s hu.1

theorem pair_class_is_matching (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (s:Fin 3) (hpair:C.uvec j s=0∧C.vvec j s=0)
    (hU:∀h i,singletonVec (C.uvec j) h→missingVec (C.vvec j) i→False)
    (hV:∀h i,missingVec (C.uvec j) i→singletonVec (C.vvec j) h→False):
    C.matching j s:=by
  have hli:=products_independent C hT ha ha1
  rcases vec_shape_complete (C.uvec j) (uvec_nonzero C hli j) with hd|⟨h,hs⟩|⟨i,hi⟩
  · exact False.elim (hd s hpair.1)
  · rcases vec_shape_complete (C.vvec j) (vvec_nonzero C hli j) with hd|⟨h',hs'⟩|⟨i,hi⟩
    · exact False.elim (hd s hpair.2)
    · exact False.elim (both_singleton_forbidden C hT ha ha1 hOld hNo j h h' hs hs')
    · exact False.elim (hU h i hs hi)
  · have he:i=s:=by by_contra hn;exact hi.2 s (Ne.symm hn) hpair.1
    subst i
    rcases vec_shape_complete (C.vvec j) (vvec_nonzero C hli j) with hd|⟨h,hs⟩|⟨i,hi'⟩
    · exact False.elim (hd s hpair.2)
    · exact False.elim (hV h s hi hs)
    · have he:i=s:=by by_contra hn;exact hi'.2 s (Ne.symm hn) hpair.2
      subst i
      exact ⟨hi,hi'⟩

theorem matching_card_le (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (s:Fin 3):
    (C.Mset s).card≤2:=by
  apply (Finset.card_le_card (show C.Mset s⊆C.Pset s from ?_)).trans (Pset_cap C hT ha ha1 s)
  intro j hj
  obtain ⟨hu,hv⟩:=(Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hv.1⟩

theorem matching_double_column (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (s:Fin 3) (h:(C.Mset s).card=2):
    (∀i,i≠s→ C.Kmat i s=0) ∧ (∀i,i≠s→ C.Kmirror i s=0):=by
  have hn:¬(C.Mset s).card≤1:=by omega
  rw [Finset.card_le_one] at hn
  push_neg at hn
  obtain ⟨j,hj,k,hk,hne⟩:=hn
  exact matching_double_empty C hT ha ha1 j k hne s (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2

theorem both_exception_matching_cap (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3)
    (he:C.uException j h∨C.vException j h):
    (C.Mset 1).card≤1 ∧ (C.Mset 2).card≤1:=by
  have h1:=matching_card_le C hT ha ha1 1
  have h2:=matching_card_le C hT ha ha1 2
  constructor
  · by_contra! hn
    have he1:=matching_double_column C hT ha ha1 1 (by omega)
    rcases he with he|he
    · exact (uException_zero_row C hT ha ha1 j h he).1 (he1.1 0 (by decide))
    · exact (vException_zero_row C hT ha ha1 j h he).1 (he1.2 0 (by decide))
  · by_contra! hn
    have he2:=matching_double_column C hT ha ha1 2 (by omega)
    rcases he with he|he
    · exact (uException_zero_row C hT ha ha1 j h he).2.1 (he2.1 0 (by decide))
    · exact (vException_zero_row C hT ha ha1 j h he).2.1 (he2.2 0 (by decide))

#print axioms singleton_missing_at_occupied
#print axioms missing_singleton_at_occupied
#print axioms pair_class_is_matching
#print axioms matching_card_le
#print axioms matching_double_column
#print axioms both_exception_matching_cap
end M3Weighted233

/-! Canonical source body: Weighted233NoDense -/
/-! The exact covers force at least one dense selector. This proof
uses only per-coordinate pair caps, star uniqueness, and the empty
incoming columns of double-matching classes. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem card_union_three_le {A:Type*} [DecidableEq A] (F:Fin 3→Finset A):
    (F 0∪F 1∪F 2).card≤(F 0).card+(F 1).card+(F 2).card:=by
  have h1:=Finset.card_union_le (F 0) (F 1)
  have h2:=Finset.card_union_le (F 0∪F 1) (F 2)
  omega

theorem cover_card_lower (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown):
    9≤C.Dset.card+((C.Uset 0).card+(C.Vset 0).card)+((C.Uset 1).card+(C.Vset 1).card)+
      ((C.Uset 2).card+(C.Vset 2).card)+(C.Pset 0).card+(C.Pset 1).card+(C.Pset 2).card:=by
  have h :=congrArg Finset.card (all_pattern_cover C hT ha ha1 hOld hNo)
  simp only [Finset.card_univ,Fintype.card_fin] at h
  have hU:=card_union_three_le C.Uset
  have hV:=card_union_three_le C.Vset
  have hP:=card_union_three_le C.Pset
  have h1:=Finset.card_union_le C.Dset C.Uall
  have h2:=Finset.card_union_le (C.Dset∪C.Uall) C.Vall
  have h3:=Finset.card_union_le (C.Dset∪C.Uall∪C.Vall) C.Pall
  change C.Uall.card≤_ at hU
  change C.Vall.card≤_ at hV
  change C.Pall.card≤_ at hP
  omega

theorem occupied_of_sum_positive (C:Chart K) (h:Fin 3)
    (hp:0<(C.Uset h).card+(C.Vset h).card):
    (C.Uset h).Nonempty∨(C.Vset h).Nonempty:=by
  by_cases hu:(C.Uset h).Nonempty
  · exact Or.inl hu
  · right
    apply Finset.card_pos.mp
    have hu0:(C.Uset h).card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hu)
    omega

theorem pair_equals_matching_card (C:Chart K) (s:Fin 3)
    (h:∀j∈C.Pset s,C.matching j s):(C.Pset s).card=(C.Mset s).card:=by
  congr 1
  ext j
  constructor
  · intro hj;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j hj⟩
  · intro hj
    obtain ⟨hu,hv⟩:=(Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hv.1⟩

theorem dense_exists (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown):
    ∃j,C.dense j:=by
  classical
  by_contra hn
  have hD:C.Dset.card=0:=by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    exact hn ⟨j,(Finset.mem_filter.mp hj).2⟩
  have hcount:=cover_card_lower C hT ha ha1 hOld hNo
  rw [hD] at hcount
  have hUc:=Uset_cap C hT ha ha1
  have hVc:=Vset_cap C hT ha ha1
  have hPc:=Pset_cap C hT ha ha1
  have hU0:=hUc 0;have hU1:=hUc 1;have hU2:=hUc 2
  have hV0:=hVc 0;have hV1:=hVc 1;have hV2:=hVc 2
  have hP0:=hPc 0;have hP1:=hPc 1;have hP2:=hPc 2
  by_cases hEx:(∃j h,C.uException j h)∧(∃j h,C.vException j h)
  · obtain ⟨⟨j,h,hj⟩,⟨k,i,hk⟩⟩:=hEx
    have hno:=both_exception_orientations_no_zero_star C hT ha ha1 j k h i hj hk
    have hU0':(C.Uset 0).card=0:=by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl;exact (hno l).1 (Finset.mem_filter.mp hl).2
    have hV0':(C.Vset 0).card=0:=by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl;exact (hno l).2 (Finset.mem_filter.mp hl).2
    have hocc1:=occupied_of_sum_positive C 1 (by omega)
    have hocc2:=occupied_of_sum_positive C 2 (by omega)
    have hK:=uException_zero_row C hT ha ha1 j h hj
    have hK':=vException_zero_row C hT ha ha1 k i hk
    have hM:∀s,(C.Pset s).card=(C.Mset s).card:=by
      intro s
      apply pair_equals_matching_card C s
      intro l hl
      apply pair_class_is_matching C hT ha ha1 hOld hNo l s (Finset.mem_filter.mp hl).2
      · intro t r hu hv
        fin_cases t
        · have hg:=singleton_pair_Bactive C hT ha ha1 hOld hNo l 0 r hu hv
          exact hK'.1 (singleton_Bactive_row_zero C hT ha ha1 l 0 hu hg 1 (by decide))
        · exact singleton_missing_at_occupied C hT ha ha1 hOld hNo l 1 r hu hv hocc1
        · exact singleton_missing_at_occupied C hT ha ha1 hOld hNo l 2 r hu hv hocc2
      · intro t r hu hv
        fin_cases t
        · have hf:=pair_singleton_Cactive C hT ha ha1 hOld hNo l 0 r hu hv
          exact hK.1 (singleton_Cactive_row_zero C hT ha ha1 l 0 hv hf 1 (by decide))
        · exact missing_singleton_at_occupied C hT ha ha1 hOld hNo l 1 r hu hv hocc1
        · exact missing_singleton_at_occupied C hT ha ha1 hOld hNo l 2 r hu hv hocc2
    obtain ⟨hb1,hb2⟩:=both_exception_matching_cap C hT ha ha1 j h (Or.inl hj)
    rw [←hM 1] at hb1
    rw [←hM 2] at hb2
    omega
  · have hPer:∀h,(C.Uset h).card+(C.Vset h).card≤1:=by
      intro h
      by_cases hU:(C.Uset h).Nonempty
      · have hV:¬(C.Vset h).Nonempty:=by
          intro hV
          obtain ⟨j,hj⟩:=hU
          obtain ⟨k,hk⟩:=hV
          have he:=opposite_stars_exceptional C hT ha ha1 j k h (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
          exact hEx ⟨⟨j,h,he.1⟩,⟨k,h,he.2⟩⟩
        have h0:(C.Vset h).card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hV)
        have h1:=hUc h
        omega
      · have h0:(C.Uset h).card=0:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
        have h1:=hVc h
        omega
    have hper0:=hPer 0;have hper1:=hPer 1;have hper2:=hPer 2
    have hocc (h:Fin 3):(C.Uset h).Nonempty∨(C.Vset h).Nonempty:=by
      apply occupied_of_sum_positive C h
      fin_cases h
      · change 0<(C.Uset 0).card+(C.Vset 0).card;omega
      · change 0<(C.Uset 1).card+(C.Vset 1).card;omega
      · change 0<(C.Uset 2).card+(C.Vset 2).card;omega
    have hM:∀s,(C.Pset s).card=(C.Mset s).card:=by
      intro s
      apply pair_equals_matching_card C s
      intro l hl
      apply pair_class_is_matching C hT ha ha1 hOld hNo l s (Finset.mem_filter.mp hl).2
      · intro h r hu hv;exact singleton_missing_at_occupied C hT ha ha1 hOld hNo l h r hu hv (hocc h)
      · intro h r hu hv;exact missing_singleton_at_occupied C hT ha ha1 hOld hNo l h r hu hv (hocc h)
    have hP1':(C.Pset 1).card=2:=by omega
    have hP2':(C.Pset 2).card=2:=by omega
    rw [hM 1] at hP1'
    rw [hM 2] at hP2'
    have hM1:=matching_double_column C hT ha ha1 1 hP1'
    have hM2:=matching_double_column C hT ha ha1 2 hP2'
    rcases hocc 0 with ⟨l,hl⟩|⟨l,hl⟩
    · obtain ⟨s,hs,hn⟩:=uStar_primary_nonempty C hT ha ha1 l 0 (Finset.mem_filter.mp hl).2
      fin_cases s
      · exact hs rfl
      · exact hn (hM1.1 0 (by decide))
      · exact hn (hM2.1 0 (by decide))
    · obtain ⟨s,hs,hn⟩:=vStar_mirror_nonempty C hT ha ha1 l 0 (Finset.mem_filter.mp hl).2
      fin_cases s
      · exact hs rfl
      · exact hn (hM1.2 0 (by decide))
      · exact hn (hM2.2 0 (by decide))

#print axioms dense_exists
end M3Weighted233

/-! Canonical source body: Weighted233DenseGeometry -/

namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem dense_all_rows (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    ∀h,(∃s,s≠h∧C.Kmat h s≠0)∧(∃s,s≠h∧C.Kmirror h s≠0):=by
  intro h; exact ⟨primary_row_nonempty C hT ha ha1 j h (hd.1 h) (fun s _=>hd.2 s),
    mirror_row_nonempty C hT ha ha1 j h (hd.2 h) (fun s _=>hd.1 s)⟩

theorem dense_all_pair_matching (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (hd:C.dense j):∀s,C.Pset s=C.Mset s:=by
  intro s
  ext l
  constructor
  · intro hl
    have hm:C.matching l s:=by
      apply pair_class_is_matching C hT ha ha1 hOld hNo l s (Finset.mem_filter.mp hl).2
      · intro h r hu hv
        have hg:=singleton_pair_Bactive C hT ha ha1 hOld hNo l h r hu hv
        obtain ⟨t,ht,hn⟩:=(dense_all_rows C hT ha ha1 j hd h).2
        exact hn (singleton_Bactive_row_zero C hT ha ha1 l h hu hg t ht)
      · intro h r hu hv
        have hf:=pair_singleton_Cactive C hT ha ha1 hOld hNo l h r hu hv
        obtain ⟨t,ht,hn⟩:=(dense_all_rows C hT ha ha1 j hd h).1
        exact hn (singleton_Cactive_row_zero C hT ha ha1 l h hv hf t ht)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩
  · intro hl
    obtain ⟨hu,hv⟩:=(Finset.mem_filter.mp hl).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu.1,hv.1⟩

theorem dense_all_uStar_exception (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j)
    (k:Fin 9) (h:Fin 3) (hs:C.uStar k h):C.uException k h:=by
  refine ⟨hs,?_⟩
  by_contra hn
  obtain ⟨s,hs0,hs1⟩:=(dense_all_rows C hT ha ha1 j hd h).2
  exact hs1 (singleton_Bactive_row_zero C hT ha ha1 k h hs.1 hn s hs0)

theorem dense_all_vStar_exception (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j)
    (k:Fin 9) (h:Fin 3) (hs:C.vStar k h):C.vException k h:=by
  refine ⟨hs,?_⟩
  by_contra hn
  obtain ⟨s,hs0,hs1⟩:=(dense_all_rows C hT ha ha1 j hd h).1
  exact hs1 (singleton_Cactive_row_zero C hT ha ha1 k h hs.2 hn s hs0)

theorem dense_zero_star_classes_empty (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j):
    C.Uset 0=∅ ∧ C.Vset 0=∅:=by
  constructor
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have he:=dense_all_uStar_exception C hT ha ha1 j hd k 0 (Finset.mem_filter.mp hk).2
    have hh:=uException_index C hT ha ha1 k 0 he
    rcases hh with ⟨hh,_⟩|⟨hh,_⟩ <;>exact (by decide : (0:Fin 3)≠_) hh
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have he:=dense_all_vStar_exception C hT ha ha1 j hd k 0 (Finset.mem_filter.mp hk).2
    have hh:=vException_index C hT ha ha1 k 0 he
    rcases hh with ⟨hh,_⟩|⟨hh,_⟩ <;>exact (by decide : (0:Fin 3)≠_) hh

theorem dense_matching_double_distinct_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (hd:C.dense j)
    (f g:Fin 3) (hne:f≠g) (hf:(C.Mset f).card=2) (hg:(C.Mset g).card=2):False:=by
  have he1:∀i,i≠f→ C.Kmat i f=0:=(matching_double_column C hT ha ha1 f hf).1
  have he2:∀i,i≠g→ C.Kmat i g=0:=(matching_double_column C hT ha ha1 g hg).1
  obtain ⟨h,hf',hg'⟩:∃h:Fin 3,h≠f∧h≠g:=by fin_cases f <;>fin_cases g <;>first|contradiction|decide
  obtain ⟨s,hs,hn⟩:=(dense_all_rows C hT ha ha1 j hd h).1
  have hsg:s=f∨s=g:=by fin_cases h <;>fin_cases f <;>fin_cases g <;>fin_cases s <;>simp_all
  rcases hsg with he|he
  · subst s;exact hn (he1 h hf')
  · subst s;exact hn (he2 h hg')

theorem old_matching_nonempty (C:Chart K) (hOld:C.oldAExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0):
    (C.Mset 1).Nonempty ∧ (C.Mset 2).Nonempty:=by
  obtain ⟨h1,h2⟩:=old_A_matching C hOld ha ha1
  exact ⟨⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩⟩,
    ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩⟩⟩

theorem Uset_pairwise_disjoint (C:Chart K) {f g:Fin 3} (hne:f≠g):Disjoint (C.Uset f) (C.Uset g):=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have h1:C.uStar j f:=(Finset.mem_filter.mp hj).2
  have h2:C.uStar j g:=(Finset.mem_filter.mp hk).2
  exact h1.1.1 (h2.1.2 f hne)
theorem Vset_pairwise_disjoint (C:Chart K) {f g:Fin 3} (hne:f≠g):Disjoint (C.Vset f) (C.Vset g):=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have h1:C.vStar j f:=(Finset.mem_filter.mp hj).2
  have h2:C.vStar j g:=(Finset.mem_filter.mp hk).2
  exact h1.2.1 (h2.2.2 f hne)

theorem three_union_card {A:Type*} [DecidableEq A] (F:Fin 3→Finset A)
    (h:∀f g,f≠g→ Disjoint (F f) (F g)):
    (F 0∪F 1∪F 2).card=(F 0).card+(F 1).card+(F 2).card:=by
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h 0 2 (by decide),h 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (h 0 1 (by decide))]

theorem Uall_card (C:Chart K):
    C.Uall.card=(C.Uset 0).card+(C.Uset 1).card+(C.Uset 2).card:=
  three_union_card C.Uset (fun _ _ h=>Uset_pairwise_disjoint C h)
theorem Vall_card (C:Chart K):
    C.Vall.card=(C.Vset 0).card+(C.Vset 1).card+(C.Vset 2).card:=
  three_union_card C.Vset (fun _ _ h=>Vset_pairwise_disjoint C h)

#print axioms dense_all_rows
#print axioms dense_all_pair_matching
#print axioms dense_all_uStar_exception
#print axioms dense_all_vStar_exception
#print axioms dense_zero_star_classes_empty
#print axioms dense_matching_double_distinct_forbidden
end M3Weighted233

/-! Canonical source body: Weighted233Count -/
/-! Exact integer terminal reductions for the weighted 233 selector
classification. Every support/capacity premise is exposed. -/
namespace M3Weighted233
set_option linter.unusedVariables false

/-- Two empty incoming columns force row zero, so a no-exception dense
configuration rules out simultaneous extra matching pairs. The
five-dimensional capacity means adjoining two coordinate axes. -/
theorem no_exception_dense_counts
    (n m0 m1 m2:Nat)
    (hn:1≤n) (h0:m0≤2) (h1:m1≤2) (h2:m2≤2)
    (ht:n+m0+m1+m2=9)
    (h01:n+m0+m1+2≤9) (h02:n+m0+m2+2≤9) (h12:n+m1+m2+2≤9)
    (hempty:¬(m1=2 ∧ m2=2)) : False := by omega

/-- In the presence of either exceptional orientation, the old two
matching classes are saturated at one each. The two five-dimensional
bounds imply both exceptional orientations, and leave the precise
three terminal alternatives. -/
theorem exceptional_dense_counts
    (n x y m:Nat)
    (hn:1≤n) (hx:x≤2) (hy:y≤2) (hm:m≤2)
    (ht:n+x+y+m=7)
    (hX0:n+x+m+3≤9) (hX1:n+x+4≤9)
    (hY0:n+y+m+3≤9) (hY1:n+y+4≤9) :
    1≤x ∧ 1≤y ∧
    ((m=0 ∧ n=3 ∧ x=2 ∧ y=2) ∨
     (1≤m ∧ (x=2 ∨ y=2)) ∨
     (m=2 ∧ n=3 ∧ x=1 ∧ y=1) ∨
     (m=1 ∧ n=4 ∧ x=1 ∧ y=1)) := by omega

theorem no_dense_single_orientation_counts
    (m0 m1 m2 n:Nat)
    (hm0:m0≤2) (hm1:m1≤2) (hm2:m2≤2)
    (hn:n≤3) (ht:m0+m1+m2+n=9) :
    m0=2 ∧ m1=2 ∧ m2=2 ∧ n=3 := by omega

theorem no_dense_both_orientation_counts
    (m0 m1 m2 n:Nat)
    (hm0:m0≤2) (hm1:m1≤1) (hm2:m2≤1)
    (hn:n≤4) (ht:m0+m1+m2+n=9) : False := by omega

#print axioms no_exception_dense_counts
#print axioms exceptional_dense_counts
#print axioms no_dense_single_orientation_counts
#print axioms no_dense_both_orientation_counts
end M3Weighted233

/-! Canonical source body: Weighted233DenseCounts -/
/-! Dense graph spaces plus two coordinate axes: all counts are
 literal Finset counts of different labels, with exact span-five
 capacity and no sharp arbitrary-four assumption. -/
namespace M3Weighted233
open M3Foundation
open scoped Classical
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem denseVec_not_singleton {v:Vec3 K} {h:Fin 3}
    (hd:denseVec v) (hs:singletonVec v h):False:=
  hd (firstOther h) (hs.2 _ (firstOther_ne h))

theorem disjoint_D_Uall (C:Chart K):Disjoint C.Dset C.Uall:=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨h,hh⟩:=(mem_three_union C.Uset j).mp hk
  exact denseVec_not_singleton (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hh).2.1

theorem disjoint_D_Vall (C:Chart K):Disjoint C.Dset C.Vall:=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨h,hh⟩:=(mem_three_union C.Vset j).mp hk
  exact denseVec_not_singleton (Finset.mem_filter.mp hj).2.2 (Finset.mem_filter.mp hh).2.2

theorem disjoint_D_M (C:Chart K) (s:Fin 3):Disjoint C.Dset (C.Mset s):=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  exact (Finset.mem_filter.mp hj).2.1 s (Finset.mem_filter.mp hk).2.1.1

theorem disjoint_Uall_M (C:Chart K) (s:Fin 3):Disjoint C.Uall (C.Mset s):=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨h,hh⟩:=(mem_three_union C.Uset j).mp hj
  exact (Finset.mem_filter.mp hh).2.2 s (Finset.mem_filter.mp hk).2.2.1

theorem disjoint_Vall_M (C:Chart K) (s:Fin 3):Disjoint C.Vall (C.Mset s):=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨h,hh⟩:=(mem_three_union C.Vset j).mp hj
  exact (Finset.mem_filter.mp hh).2.1 s (Finset.mem_filter.mp hk).2.1.1

theorem disjoint_M (C:Chart K) (f g:Fin 3) (hne:f≠g):Disjoint (C.Mset f) (C.Mset g):=by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  exact (Finset.mem_filter.mp hj).2.1.2 g (Ne.symm hne) (Finset.mem_filter.mp hk).2.1.1

theorem four_union_card {A:Type*} [DecidableEq A] (D U M N:Finset A)
    (hDU:Disjoint D U) (hDM:Disjoint D M) (hDN:Disjoint D N)
    (hUM:Disjoint U M) (hUN:Disjoint U N) (hMN:Disjoint M N):
    (D∪U∪M∪N).card=D.card+U.card+M.card+N.card:=by
  have hDUM:Disjoint (D∪U) M:=Finset.disjoint_union_left.mpr ⟨hDM,hUM⟩
  have hDUN:Disjoint (D∪U) N:=Finset.disjoint_union_left.mpr ⟨hDN,hUN⟩
  have hDUMN:Disjoint (D∪U∪M) N:=Finset.disjoint_union_left.mpr ⟨hDUN,hMN⟩
  rw [Finset.card_union_of_disjoint hDUMN,Finset.card_union_of_disjoint hDUM,Finset.card_union_of_disjoint hDU]

theorem dense_X_two_axis (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (f g:Fin 3) (hfg:f≠g):
    C.Dset.card+C.Uall.card+(C.Mset f).card+(C.Mset g).card+2≤9:=by
  let R:=C.Dset∪C.Uall∪C.Mset f∪C.Mset g
  have hR:∀j∈R,∀i,i≠f→i≠g→ C.vvec j i≠0:=by
    intro j hj i hf hg
    rcases Finset.mem_union.mp hj with hj|hj
    · rcases Finset.mem_union.mp hj with hj|hj
      · rcases Finset.mem_union.mp hj with hj|hj
        · exact (Finset.mem_filter.mp hj).2.2 i
        · obtain ⟨h,hh⟩:=(mem_three_union C.Uset j).mp hj
          exact (Finset.mem_filter.mp hh).2.2 i
      · exact (Finset.mem_filter.mp hj).2.2.2 i hf
    · exact (Finset.mem_filter.mp hj).2.2.2 i hg
  have h:=Vsource_two_axis_count C hT ha ha1 f g hfg R hR
  change (C.Dset∪C.Uall∪C.Mset f∪C.Mset g).card+2≤9 at h
  rwa [four_union_card _ _ _ _ (disjoint_D_Uall C) (disjoint_D_M C f) (disjoint_D_M C g)
    (disjoint_Uall_M C f) (disjoint_Uall_M C g) (disjoint_M C f g hfg)] at h

theorem dense_Y_two_axis (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (f g:Fin 3) (hfg:f≠g):
    C.Dset.card+C.Vall.card+(C.Mset f).card+(C.Mset g).card+2≤9:=by
  let R:=C.Dset∪C.Vall∪C.Mset f∪C.Mset g
  have hR:∀j∈R,∀i,i≠f→i≠g→ C.uvec j i≠0:=by
    intro j hj i hf hg
    rcases Finset.mem_union.mp hj with hj|hj
    · rcases Finset.mem_union.mp hj with hj|hj
      · rcases Finset.mem_union.mp hj with hj|hj
        · exact (Finset.mem_filter.mp hj).2.1 i
        · obtain ⟨h,hh⟩:=(mem_three_union C.Vset j).mp hj
          exact (Finset.mem_filter.mp hh).2.1 i
      · exact (Finset.mem_filter.mp hj).2.1.2 i hf
    · exact (Finset.mem_filter.mp hj).2.1.2 i hg
  have h:=Wsource_two_axis_count C hT ha ha1 f g hfg R hR
  change (C.Dset∪C.Vall∪C.Mset f∪C.Mset g).card+2≤9 at h
  rwa [four_union_card _ _ _ _ (disjoint_D_Vall C) (disjoint_D_M C f) (disjoint_D_M C g)
    (disjoint_Vall_M C f) (disjoint_Vall_M C g) (disjoint_M C f g hfg)] at h

theorem dense_actual_count_lower (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (hd:C.dense j):
    9≤C.Dset.card+C.Uall.card+C.Vall.card+(C.Mset 0).card+(C.Mset 1).card+(C.Mset 2).card:=by
  have h:=cover_card_lower C hT ha ha1 hOld hNo
  rw [dense_all_pair_matching C hT ha ha1 hOld hNo j hd 0,
    dense_all_pair_matching C hT ha ha1 hOld hNo j hd 1,
    dense_all_pair_matching C hT ha ha1 hOld hNo j hd 2] at h
  rw [Uall_card C,Vall_card C]
  omega

theorem dense_no_exception_forbidden (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (hd:C.dense j)
    (hU:∀j h,¬C.uException j h) (hV:∀j h,¬C.vException j h):False:=by
  have hU0:C.Uall.card=0:=by
    apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨h,hh⟩:=(mem_three_union C.Uset l).mp hl
    exact hU l h (dense_all_uStar_exception C hT ha ha1 j hd l h (Finset.mem_filter.mp hh).2)
  have hV0:C.Vall.card=0:=by
    apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨h,hh⟩:=(mem_three_union C.Vset l).mp hl
    exact hV l h (dense_all_vStar_exception C hT ha ha1 j hd l h (Finset.mem_filter.mp hh).2)
  have hN:1≤C.Dset.card:=Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
  have hcount:=dense_actual_count_lower C hT ha ha1 hOld hNo j hd
  have hM0:=matching_card_le C hT ha ha1 0
  have hM1:=matching_card_le C hT ha ha1 1
  have hM2:=matching_card_le C hT ha ha1 2
  have h01:=dense_X_two_axis C hT ha ha1 0 1 (by decide)
  have h02:=dense_X_two_axis C hT ha ha1 0 2 (by decide)
  have h12:=dense_X_two_axis C hT ha ha1 1 2 (by decide)
  have hM1':(C.Mset 1).card=2:=by omega
  have hM2':(C.Mset 2).card=2:=by omega
  exact dense_matching_double_distinct_forbidden C hT ha ha1 j hd 1 2 (by decide) hM1' hM2'

/-- The arithmetic partition with inequalities only. Cases with an
extra matching label and two same-orientation exceptions are
already contradictory regardless of exact total equality. -/
theorem dense_exception_cases (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (hOld:C.oldAExact) (hNo:C.noAUnknown)
    (j:Fin 9) (hd:C.dense j) (ex:∃k h,C.uException k h∨C.vException k h):
    (C.Mset 1).card=1 ∧ (C.Mset 2).card=1 ∧
    1≤C.Uall.card ∧ C.Uall.card≤2 ∧ 1≤C.Vall.card ∧ C.Vall.card≤2 ∧
    (((C.Mset 0).card=0 ∧ C.Dset.card=3 ∧ C.Uall.card=2 ∧ C.Vall.card=2) ∨
     (1≤(C.Mset 0).card ∧ (C.Uall.card=2∨C.Vall.card=2)) ∨
     ((C.Mset 0).card=2 ∧ C.Dset.card=3 ∧ C.Uall.card=1 ∧ C.Vall.card=1) ∨
     ((C.Mset 0).card=1 ∧ C.Dset.card=4 ∧ C.Uall.card=1 ∧ C.Vall.card=1)):=by
  obtain ⟨k,h,hk⟩:=ex
  obtain ⟨hM1,hM2⟩:=both_exception_matching_cap C hT ha ha1 k h hk
  obtain ⟨hm1,hm2⟩:=old_matching_nonempty C hOld ha ha1
  have hm1':0<(C.Mset 1).card:=Finset.card_pos.mpr hm1
  have hm2':0<(C.Mset 2).card:=Finset.card_pos.mpr hm2
  have hM0:=matching_card_le C hT ha ha1 0
  obtain ⟨hU0,hV0⟩:=dense_zero_star_classes_empty C hT ha ha1 j hd
  have hUc:=Uall_card C
  have hVc:=Vall_card C
  rw [hU0,Finset.card_empty,zero_add] at hUc
  rw [hV0,Finset.card_empty,zero_add] at hVc
  have hU1:=Uset_cap C hT ha ha1 1;have hU2:=Uset_cap C hT ha ha1 2
  have hV1:=Vset_cap C hT ha ha1 1;have hV2:=Vset_cap C hT ha ha1 2
  have hN:1≤C.Dset.card:=Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
  have hcount:=dense_actual_count_lower C hT ha ha1 hOld hNo j hd
  have hx01:=dense_X_two_axis C hT ha ha1 0 1 (by decide)
  have hx12:=dense_X_two_axis C hT ha ha1 1 2 (by decide)
  have hy01:=dense_Y_two_axis C hT ha ha1 0 1 (by decide)
  have hy12:=dense_Y_two_axis C hT ha ha1 1 2 (by decide)
  omega

#print axioms dense_X_two_axis
#print axioms dense_Y_two_axis
#print axioms dense_no_exception_forbidden
#print axioms dense_exception_cases
end M3Weighted233

/-! Canonical source body: Weighted233OwnAlgebra -/
/-! Scalar simplification of the own-lift equations to the repaired
generic-a terminal equations. No denominator besides a and 1+a
is used in these identities. -/
namespace M3Weighted233
variable {K:Type*} [Field K]

theorem primary_one_incoming
    (a d u0 u1 u2 v0 v1 alpha k z f:K)
    (ha:a≠0) (ha1:1+a≠0)
    (hf:f= -u0+u1/a+d*u2/a)
    (hz:z= -u1+(1+a)*u0-(1+a)*alpha*f)
    (h:(a⁻¹*u1-z)*v0=(1+a)*f*v1*k):
    ((1+alpha)*f-d*u2/a)*v0=f*v1*k:=by
  apply mul_left_cancel₀ ha1
  calc
    _=(a⁻¹*u1-z)*v0:=by rw [hz,hf]; field_simp [ha]; ring
    _=_:=by rw [h];ring

theorem primary_two_incoming
    (a e u0 u1 u2 v0 v2 beta k z f:K)
    (ha:a≠0) (ha1:1+a≠0)
    (hf:f=(u0+e*u1+u2)/a)
    (hz:z= -u2/a-(1+a)*u0/a+(1+a)*beta*f)
    (h:(u2-z)*v0= -(1+a)*f*v2*k):
    ((1-beta)*f-e*u1/a)*v0= -f*v2*k:=by
  apply mul_left_cancel₀ ha1
  calc
    _=(u2-z)*v0:=by rw [hz,hf]; field_simp [ha]; ring
    _=_:=by rw [h];ring

theorem primary_one_cross
    (a u0 u1 v1 v2 alpha k z f:K) (ha1:1+a≠0)
    (hz:z= -u1+(1+a)*u0-(1+a)*alpha*f)
    (h:(-u1-z)*v2=(1+a)*f*v1*k):
    f*(alpha*v2-k*v1)=u0*v2:=by
  apply mul_left_cancel₀ ha1
  rw [hz] at h
  linear_combination h

theorem primary_two_cross
    (a u0 u2 v1 v2 beta k z f:K) (ha:a≠0) (ha1:1+a≠0)
    (hz:z= -u2/a-(1+a)*u0/a+(1+a)*beta*f)
    (h:(-a⁻¹*u2-z)*v1= -(1+a)*f*v2*k):
    f*(beta*v1-k*v2)=u0*v1/a:=by
  apply mul_left_cancel₀ ha1
  rw [hz] at h
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination -h

theorem mirror_one_incoming
    (a b v0 v1 v2 u0 u1 gamma k w g:K)
    (ha:a≠0) (ha1:1+a≠0)
    (hg:g=(-v0+v1+b*v2)/a)
    (hw:w= -v1/a+(1+a)*v0/a+(1+a)*gamma*g)
    (h:(v1-w)*u0= -(1+a)*g*u1*k):
    ((1-gamma)*g-b*v2/a)*u0= -g*u1*k:=by
  apply mul_left_cancel₀ ha1
  calc
    _=(v1-w)*u0:=by rw [hw,hg]; field_simp [ha]; ring
    _=_:=by rw [h];ring

theorem mirror_two_incoming
    (a c v0 v1 v2 u0 u2 eta k w g:K)
    (ha:a≠0) (ha1:1+a≠0)
    (hg:g=v0+(c*v1+v2)/a)
    (hw:w= -v2-(1+a)*v0-(1+a)*eta*g)
    (h:(a⁻¹*v2-w)*u0=(1+a)*g*u2*k):
    ((1+eta)*g-c*v1/a)*u0=g*u2*k:=by
  apply mul_left_cancel₀ ha1
  calc
    _=(a⁻¹*v2-w)*u0:=by rw [hw,hg]; field_simp [ha]; ring
    _=_:=by rw [h];ring

theorem mirror_one_cross
    (a v0 v1 u1 u2 gamma k w g:K) (ha:a≠0) (ha1:1+a≠0)
    (hw:w= -v1/a+(1+a)*v0/a+(1+a)*gamma*g)
    (h:(-a⁻¹*v1-w)*u2= -(1+a)*g*u1*k):
    g*(k*u1-gamma*u2)=v0*u2/a:=by
  apply mul_left_cancel₀ ha1
  rw [hw] at h
  simp only [div_eq_mul_inv] at h ⊢
  linear_combination h

theorem mirror_two_cross
    (a v0 v2 u1 u2 eta k w g:K) (ha1:1+a≠0)
    (hw:w= -v2-(1+a)*v0-(1+a)*eta*g)
    (h:(-v2-w)*u1=(1+a)*g*u2*k):
    g*(k*u2-eta*u1)=v0*u1:=by
  apply mul_left_cancel₀ ha1
  rw [hw] at h
  linear_combination -h

#print axioms primary_one_incoming
#print axioms primary_two_incoming
#print axioms primary_one_cross
#print axioms primary_two_cross
#print axioms mirror_one_incoming
#print axioms mirror_two_incoming
#print axioms mirror_one_cross
#print axioms mirror_two_cross
end M3Weighted233

/-! Canonical source body: Weighted233OwnConnector -/

/-! Exact chart-to-scalar connection for the repaired terminal formulas.
The needed own-coordinate nonzero assumption is explicit. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K]
set_option linter.unusedSimpArgs false

theorem Chart.z_one (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hv:C.vvec j 1≠0):
    C.z j 1= -(C.uvec j 1)+(1+C.P.a)*C.uvec j 0-
      (1+C.P.a)*C.Kmat 1 1*C.P.f (C.uvec j) 1:=by
  rw [primary_own_lift C hT ha ha1 j 1 hv]
  simp [Chart.Zform,primaryNative,primaryTri,sigma] <;> ring

theorem Chart.z_two (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hv:C.vvec j 2≠0):
    C.z j 2= -(C.uvec j 2)/C.P.a-(1+C.P.a)*C.uvec j 0/C.P.a+
      (1+C.P.a)*C.Kmat 2 2*C.P.f (C.uvec j) 2:=by
  rw [primary_own_lift C hT ha ha1 j 2 hv]
  simp [Chart.Zform,primaryNative,primaryTri,sigma,div_eq_mul_inv] <;> ring

theorem Chart.w_one (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hu:C.uvec j 1≠0):
    C.w j 1= -(C.vvec j 1)/C.P.a+(1+C.P.a)*C.vvec j 0/C.P.a+
      (1+C.P.a)*C.Kmirror 1 1*C.P.g (C.vvec j) 1:=by
  rw [mirror_own_lift C hT ha ha1 j 1 hu]
  simp [Chart.Wform,mirrorNative,mirrorTri,tau,div_eq_mul_inv] <;> ring

theorem Chart.w_two (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hu:C.uvec j 2≠0):
    C.w j 2= -(C.vvec j 2)-(1+C.P.a)*C.vvec j 0-
      (1+C.P.a)*C.Kmirror 2 2*C.P.g (C.vvec j) 2:=by
  rw [mirror_own_lift C hT ha ha1 j 2 hu]
  simp [Chart.Wform,mirrorNative,mirrorTri,tau,div_eq_mul_inv] <;> ring

theorem Chart.primary_incoming_one (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hv:C.vvec j 1≠0):
    ((1+C.Kmat 1 1)*C.P.f (C.uvec j) 1-C.P.d*C.uvec j 2/C.P.a)*C.vvec j 0
      =C.P.f (C.uvec j) 1*C.vvec j 1*C.Kmat 1 0:=by
  apply primary_one_incoming C.P.a C.P.d (C.uvec j 0) (C.uvec j 1) (C.uvec j 2)
    (C.vvec j 0) (C.vvec j 1) (C.Kmat 1 1) (C.Kmat 1 0) (C.z j 1) _ ha ha1
    (by rfl) (C.z_one hT ha ha1 j hv)
  simpa [primaryDelta,sigma] using primary_lift C hT ha ha1 j 1 0 (by decide)

theorem Chart.primary_incoming_two (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hv:C.vvec j 2≠0):
    ((1-C.Kmat 2 2)*C.P.f (C.uvec j) 2-C.P.e*C.uvec j 1/C.P.a)*C.vvec j 0
      = -(C.P.f (C.uvec j) 2)*C.vvec j 2*C.Kmat 2 0:=by
  apply primary_two_incoming C.P.a C.P.e (C.uvec j 0) (C.uvec j 1) (C.uvec j 2)
    (C.vvec j 0) (C.vvec j 2) (C.Kmat 2 2) (C.Kmat 2 0) (C.z j 2) _ ha ha1
    (by rfl) (C.z_two hT ha ha1 j hv)
  simpa [primaryDelta,sigma] using primary_lift C hT ha ha1 j 2 0 (by decide)

theorem Chart.primary_cross_one (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hv:C.vvec j 1≠0):
    C.P.f (C.uvec j) 1*(C.Kmat 1 1*C.vvec j 2-C.Kmat 1 2*C.vvec j 1)
      =C.uvec j 0*C.vvec j 2:=by
  apply primary_one_cross C.P.a (C.uvec j 0) (C.uvec j 1) (C.vvec j 1)
    (C.vvec j 2) (C.Kmat 1 1) (C.Kmat 1 2) (C.z j 1) _ ha1
    (C.z_one hT ha ha1 j hv)
  simpa [primaryDelta,sigma] using primary_lift C hT ha ha1 j 1 2 (by decide)

theorem Chart.primary_cross_two (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hv:C.vvec j 2≠0):
    C.P.f (C.uvec j) 2*(C.Kmat 2 2*C.vvec j 1-C.Kmat 2 1*C.vvec j 2)
      =C.uvec j 0*C.vvec j 1/C.P.a:=by
  apply primary_two_cross C.P.a (C.uvec j 0) (C.uvec j 2) (C.vvec j 1)
    (C.vvec j 2) (C.Kmat 2 2) (C.Kmat 2 1) (C.z j 2) _ ha ha1
    (C.z_two hT ha ha1 j hv)
  simpa [primaryDelta,sigma] using primary_lift C hT ha ha1 j 2 1 (by decide)

theorem Chart.mirror_incoming_one (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hu:C.uvec j 1≠0):
    ((1-C.Kmirror 1 1)*C.P.g (C.vvec j) 1-C.P.b*C.vvec j 2/C.P.a)*C.uvec j 0
      = -(C.P.g (C.vvec j) 1)*C.uvec j 1*C.Kmirror 1 0:=by
  apply mirror_one_incoming C.P.a C.P.b (C.vvec j 0) (C.vvec j 1) (C.vvec j 2)
    (C.uvec j 0) (C.uvec j 1) (C.Kmirror 1 1) (C.Kmirror 1 0) (C.w j 1) _ ha ha1
    (by rfl) (C.w_one hT ha ha1 j hu)
  simpa [mirrorDelta,tau] using mirror_lift C hT ha ha1 j 1 0 (by decide)

theorem Chart.mirror_incoming_two (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hu:C.uvec j 2≠0):
    ((1+C.Kmirror 2 2)*C.P.g (C.vvec j) 2-C.P.c*C.vvec j 1/C.P.a)*C.uvec j 0
      =C.P.g (C.vvec j) 2*C.uvec j 2*C.Kmirror 2 0:=by
  apply mirror_two_incoming C.P.a C.P.c (C.vvec j 0) (C.vvec j 1) (C.vvec j 2)
    (C.uvec j 0) (C.uvec j 2) (C.Kmirror 2 2) (C.Kmirror 2 0) (C.w j 2) _ ha ha1
    (by rfl) (C.w_two hT ha ha1 j hu)
  simpa [mirrorDelta,tau] using mirror_lift C hT ha ha1 j 2 0 (by decide)

theorem Chart.mirror_cross_one (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hu:C.uvec j 1≠0):
    C.P.g (C.vvec j) 1*(C.Kmirror 1 2*C.uvec j 1-C.Kmirror 1 1*C.uvec j 2)
      =C.vvec j 0*C.uvec j 2/C.P.a:=by
  apply mirror_one_cross C.P.a (C.vvec j 0) (C.vvec j 1) (C.uvec j 1)
    (C.uvec j 2) (C.Kmirror 1 1) (C.Kmirror 1 2) (C.w j 1) _ ha ha1
    (C.w_one hT ha ha1 j hu)
  simpa [mirrorDelta,tau] using mirror_lift C hT ha ha1 j 1 2 (by decide)

theorem Chart.mirror_cross_two (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (hu:C.uvec j 2≠0):
    C.P.g (C.vvec j) 2*(C.Kmirror 2 1*C.uvec j 2-C.Kmirror 2 2*C.uvec j 1)
      =C.vvec j 0*C.uvec j 1:=by
  apply mirror_two_cross C.P.a (C.vvec j 0) (C.vvec j 2) (C.uvec j 1)
    (C.uvec j 2) (C.Kmirror 2 2) (C.Kmirror 2 1) (C.w j 2) _ ha1
    (C.w_two hT ha ha1 j hu)
  simpa [mirrorDelta,tau] using mirror_lift C hT ha ha1 j 2 1 (by decide)

#print axioms Chart.z_one
#print axioms Chart.z_two
#print axioms Chart.w_one
#print axioms Chart.w_two
#print axioms Chart.primary_incoming_one
#print axioms Chart.primary_incoming_two
#print axioms Chart.primary_cross_one
#print axioms Chart.primary_cross_two
#print axioms Chart.mirror_incoming_one
#print axioms Chart.mirror_incoming_two
#print axioms Chart.mirror_cross_one
#print axioms Chart.mirror_cross_two
end M3Weighted233
