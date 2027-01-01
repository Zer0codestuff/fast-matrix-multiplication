import PhysicalAnnFrame
import PlaneCountsBase
import ExactPlaneEight
import BPlaneCountWitnesses
import BPlaneCoreFamily
import PhysicalAxisFamily
import SplitUnassignedHigh
import BPlaneSelectorsFamily
import BUniformFamily
import BPlaneCountPredicates

/- SOURCE PhysicalPlaneEight.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

noncomputable def Wplane (j:Fin (s.size d)):Finset I:=by
  classical
  exact Finset.univ.filter (fun x:I=>wRow fr.T (fr.drow j) x=0)

theorem Wplane_mem (x:I) (j:Fin (s.size d)):x∈fr.Wplane j↔wRow fr.T (fr.drow j) x=0:=by classical simp [Wplane]

theorem Wplane_card (hI:Fintype.card I≤21) (j:Fin (s.size d)):(fr.Wplane j).card≤8:=by
  have hr:fr.drow j≠0:=(fr.d_facts j).2.1
  have hd:Module.finrank K (dotLin (fr.drow j)).ker=2:=by
    have hn:dotLin (fr.drow j)≠0:=by intro he;exact hr (dotLin_injective (by simpa using he))
    have he:=nonzeroForm_ker_finrank (dotLin (fr.drow j)) hn
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at he
    omega
  exact sharp_planeCapacity fr.minimal.1.rotate.rotate (by simp) (by simp) (by simp) hI _ hd _
    (fun x hx=>(wRow_eq_zero_iff fr.T _ x).mp ((fr.Wplane_mem x j).mp hx))

theorem other_axis_arith (fr:AnnPhysicalFrame (K:=K) F k d):3-(3-k-d)-d=k:=by
  have hk:=fr.hk;have hd:=fr.hd;have hkd:=fr.hkd;omega

theorem literal_plane_subset (hs:∀a<3,s.size a≤5) (j:Fin (s.size d)):
    (F.literal hs).actualFilter (planePred s F.graph (3-k-d) d j)⊆fr.Wplane j:=by
  intro x hx
  apply (fr.Wplane_mem x j).mpr
  apply fr.ann_zero hs x j
  have hh:=(Finset.mem_filter.mp hx).2.2
  simpa only [planePred,fr.other_axis_arith,StationFamilies.literal_label_exact] using hh

theorem other_d_in_Wplane (hI:Fintype.card I≤21) (j j':Fin (s.size d)) (hn:j'≠j)
    (h8:(fr.Wplane j).card=8):F.supports d j'⊆fr.Wplane j:=by
  have hD:=fr.d_facts j
  have hD':=fr.d_facts j'
  have hd:Disjoint (F.supports d j) (F.supports d j'):=F.disjoint d j j' fr.hd j.isLt j'.isLt
    (fun he=>hn (Fin.ext he.symm))
  rw [←hD.2.2,←hD'.2.2] at hd
  have hsub:=exact_saturated_plane8_no_cross fr.minimal.1 hI (fr.dcol j) (fr.dcol j') (fr.drow j) (fr.drow j')
    hD.1 hD'.1 hD.2.1 hD'.2.1 (hD.2.2.symm ▸ (fr.atomD j j.isLt).1)
    (hD'.2.2.symm ▸ (fr.atomD j' j'.isLt).1) hd (fr.Wplane j) h8
    (fun x hx=>(fr.Wplane_mem x j).mp hx)
  rwa [hD'.2.2] at hsub

theorem Wplane_C_count (hI:Fintype.card I≤21) (j:Fin (s.size d)) (h8:(fr.Wplane j).card=8):s.size d≤3:=by
  classical
  let J:Finset (Fin (s.size d)):=Finset.univ.erase j
  let R:=J.biUnion (fun i=>F.supports d i)
  have hpair:(J:Set (Fin (s.size d))).PairwiseDisjoint (fun i=>F.supports d i):=by
    intro i hi i' hi' hn
    exact F.disjoint d i i' fr.hd i.isLt i'.isLt (fun he=>hn (Fin.ext he))
  have hR:R.card=3*(s.size d-1):=by
    unfold R
    rw [Finset.card_biUnion hpair]
    have he:∀i∈J,(F.supports d i).card=3:=fun i _=>F.size3 d i fr.hd i.isLt
    simp only [Finset.sum_congr rfl he,Finset.sum_const,Nat.nsmul_eq_mul]
    have hJ:J.card=s.size d-1:=by unfold J;rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    rw [hJ,Nat.mul_comm]
  have hsub:R⊆fr.Wplane j:=by
    intro x hx
    obtain ⟨i,hi,hx'⟩:=Finset.mem_biUnion.mp hx
    exact fr.other_d_in_Wplane hI j i (Finset.mem_erase.mp hi).1 h8 hx'
  have hle:=Finset.card_le_card hsub
  rw [hR,h8] at hle
  omega

theorem A_tail_in_Wplane (hI:Fintype.card I≤21) (j:Fin (s.size d)) (i i':Fin (s.size (3-k-d)))
    (hHit:(F.supports (3-k-d) i'∩F.supports d j).Nonempty) (h8:(fr.Wplane j).card=8)
    (x:I) (hx:x∈F.supports (3-k-d) i) (hx':x∉F.supports d j):x∈fr.Wplane j:=by
  obtain ⟨h3,q,p,hq,hp,he⟩:=fr.atomA i i.isLt
  have hD:=fr.d_facts j
  by_cases hn:i=i'
  · subst i'
    rw [←he,←hD.2.2] at hHit
    exact (fr.Wplane_mem x j).mpr (hit_atom_tail_plane fr.minimal.1 q p _ _ hq hp (by simp)
      (he.symm ▸ h3) hHit x (Finset.mem_sdiff.mpr ⟨he.symm ▸ hx,hD.2.2.symm ▸ hx'⟩))
  · obtain ⟨h3',q',p',hq',hp',he'⟩:=fr.atomA i' i'.isLt
    have hdisj:Disjoint (F.supports (3-k-d) i) (F.supports (3-k-d) i'):=
      F.disjoint (3-k-d) i i' fr.other_lt i.isLt i'.isLt (fun he=>hn (Fin.ext he))
    rw [←he,←he'] at hdisj
    rw [←he',←hD.2.2] at hHit
    exact exact_saturated_plane8_A_hit_propagation fr.minimal.1 hI _ _ hD.1 hD.2.1
      (hD.2.2.symm ▸ (fr.atomD j j.isLt).1) q q' p p' hq hq' hp hp' (he.symm ▸ h3) (he'.symm ▸ h3') hdisj hHit
      (fr.Wplane j) h8 (fun x hx=>(fr.Wplane_mem x j).mp hx) x (he.symm ▸ hx) (hD.2.2.symm ▸ hx')

theorem need_in_Wplane (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d)) (h8:(fr.Wplane j).card=8)
    (x:I) (hx:needPred (F.literal hs) (3-k-d) d j (F.label x)=true):x∈fr.Wplane j:=by
  classical
  unfold needPred at hx
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_eq_false_iff_ne,decide_eq_true_eq] at hx
  have hnot:labAt (F.label x) d≠j.val:=by simpa using hx.1.1
  rcases hx.2 with hD|hA
  · have hi:labAt (F.label x) d<s.size d:=of_decide_eq_true hD
    let i:Fin (s.size d):=⟨labAt (F.label x) d,hi⟩
    exact fr.other_d_in_Wplane hI j i (fun he=>hnot (congrArg Fin.val he)) h8
      ((F.label_mem hs d i x fr.hd hi).mp rfl)
  · have hi:labAt (F.label x) (3-k-d)<s.size (3-k-d):=of_decide_eq_true hA.1
    let i:Fin (s.size (3-k-d)):=⟨labAt (F.label x) (3-k-d),hi⟩
    obtain ⟨y,hy⟩:=hA.2
    have hY:ownZPred s (3-k-d) d j (F.label y)=true:=(Finset.mem_filter.mp hy).2.2
    have hpair:labAt (F.label y) d=j.val ∧ has s (3-k-d) (F.label y)=true:=by
      simpa [ownZPred] using hY
    have hi':labAt (F.label y) (3-k-d)<s.size (3-k-d):=of_decide_eq_true hpair.2
    let i':Fin (s.size (3-k-d)):=⟨labAt (F.label y) (3-k-d),hi'⟩
    have hHit:(F.supports (3-k-d) i'∩F.supports d j).Nonempty:=
      ⟨y,Finset.mem_inter.mpr ⟨(F.label_mem hs _ i' y fr.other_lt hi').mp rfl,(F.label_mem hs d j y fr.hd j.isLt).mp hpair.1⟩⟩
    exact fr.A_tail_in_Wplane hI j i i' hHit h8 x ((F.label_mem hs _ i x fr.other_lt hi).mp rfl)
      (fun hh=>hnot ((F.label_mem hs d j x fr.hd j.isLt).mpr hh))

theorem eight_p8bad_false (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d)) (h8:(fr.Wplane j).card=8):
    physicalP8Bad (F.literal hs) (3-k-d) d j=false:=by
  classical
  unfold physicalP8Bad
  have hd:=fr.Wplane_C_count hI j h8
  have hsub:(F.literal hs).actualFilter (fun l=>planePred s F.graph (3-k-d) d j l || needPred (F.literal hs) (3-k-d) d j l)⊆fr.Wplane j:=by
    intro x hx
    have hh:=(Finset.mem_filter.mp hx).2.2
    simp only [Bool.or_eq_true] at hh
    rcases hh with hh|hh
    · exact fr.literal_plane_subset hs j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1,hh⟩)
    · exact fr.need_in_Wplane hI hs j h8 x hh
  have hmass:=Finset.card_le_card hsub
  rw [h8] at hmass
  have hnone:(F.literal hs).actualAny (fun l=>has s (3-(3-k-d)-d) l &&
      (needPred (F.literal hs) (3-k-d) d j l && keyEdges s F.graph (3-(3-k-d)-d) (labAt l (3-(3-k-d)-d)) d j))=false:=by
    unfold LiteralIncidence.actualAny
    apply decide_eq_false
    intro hnon
    obtain ⟨x,hx⟩:=hnon
    have hcond:=(Finset.mem_filter.mp hx).2.2
    simp only [fr.other_axis_arith,Bool.and_eq_true,StationFamilies.literal_label_exact] at hcond
    have hi:labAt (F.label x) k<s.size k:=of_decide_eq_true hcond.1
    let i:Fin (s.size k):=⟨labAt (F.label x) k,hi⟩
    have hz:=fr.wrow_zero_k_miss x i j ((F.label_mem hs k i x fr.hk hi).mp rfl)
      ((fr.Wplane_mem x j).mp (fr.need_in_Wplane hI hs j h8 x hcond.2.1))
    rw [hz] at hcond
    simp at hcond
  have hn:¬9≤(F.literal hs).actualCount (fun l=>planePred s F.graph (3-k-d) d j l || needPred (F.literal hs) (3-k-d) d j l):=by
    unfold LiteralIncidence.actualCount
    omega
  simp [show ¬s.size d≥4 by omega,hn,hnone]

end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.eight_p8bad_false

/- SOURCE TwoMissActual.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem strict_twoMiss_actual (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (hcover:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (hbad:physicalP8Bad (F.literal hs) (3-k-d) d j=true)
    (htwo:physicalTwoMiss (F.literal hs) (3-k-d) d j=true):False:=by
  classical
  have ha:=fr.other_lt;have hd:=fr.hd;have hac:=fr.other_ne_d
  obtain ⟨W⟩:=F.twoMiss_witness_exists hs (3-k-d) d ha hd hac j htwo
  have hk:3-(3-k-d)-d=k:=fr.other_axis_arith
  -- Rewrite the witness's third axis to literal k.
  generalize he:(3-(3-k-d)-d)=b at W
  have hb:b=k:=he.symm.trans hk
  clear he
  subst b
  have hI7:(fr.Wplane j).card≤7:=by
    have hI8:=fr.Wplane_card hI j
    by_contra hn
    have h8:(fr.Wplane j).card=8:=by omega
    have hz:=fr.eight_p8bad_false hI hs j h8
    simp [hbad] at hz
  have hD:=fr.d_facts j;have hD':=fr.d_facts W.c'
  obtain ⟨hA3,q,p,hq,hp,hA⟩:=fr.atomA W.ai W.ai.isLt
  have hK1:=fr.k_facts W.b₁;have hK2:=fr.k_facts W.b₂
  have hG3: (F.supports k W.b₁).card=3:=(fr.atomK W.b₁ W.b₁.isLt).1
  have hH3: (F.supports k W.b₂).card=3:=(fr.atomK W.b₂ W.b₂.isLt).1
  have hGH:Disjoint (F.supports k W.b₁) (F.supports k W.b₂):=F.disjoint k W.b₁ W.b₂ fr.hk W.b₁.isLt W.b₂.isLt (fun he=>W.hb (Fin.ext he))
  have hX:Disjoint (F.supports k W.b₁∪F.supports k W.b₂) ({W.x,W.y}:Finset I):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxc:x∈F.supports d j:=by
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact W.hx
      · have he:=Finset.mem_singleton.mp hy
        exact he.symm ▸ W.hy
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Finset.disjoint_left.mp ((fr.edgeMiss k d W.b₁ j fr.hk fr.hd fr.hkd W.b₁.isLt j.isLt).mp W.missed₁) hx hxc
    · exact Finset.disjoint_left.mp ((fr.edgeMiss k d W.b₂ j fr.hk fr.hd fr.hkd W.b₂.isLt j.isLt).mp W.missed₂) hx hxc
  have hU:∀x∈({W.x,W.y}:Finset I),∀R:Finset I,CAtom fr.T.rotate R→x∉R:=by
    intro x hx R hR
    obtain ⟨i,hi,he⟩:=hcover R hR
    rw [←he]
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact W.uncovered_x i hi
    · have he':x=W.y:=Finset.mem_singleton.mp hx
      subst x
      exact W.uncovered_y i hi
  exact exact_strict_two_miss_incidence fr.minimal.1 hI (fr.dcol j) (fr.drow j) q p (fr.dcol W.c') (fr.drow W.c')
    hD.1 hD.2.1 hq hp hD'.1 hD'.2.1 (hD.2.2.symm ▸ (fr.atomD j j.isLt).1) (hA.symm ▸ hA3)
    (hD'.2.2.symm ▸ (fr.atomD W.c' W.c'.isLt).1) W.x W.y W.z W.hxy W.hxz W.hyz
    (hD.2.2.symm ▸ W.hx) (hD.2.2.symm ▸ W.hy) (hD.2.2.symm ▸ W.hz) (hA.symm ▸ W.hzA)
    (fr.kcol W.b₁) (fr.kcol W.b₂) (fr.krow W.b₁) (fr.krow W.b₂) hK1.1 hK2.1 hK1.2.1 hK2.2.1
    (fr.k_pair_independent hI W.b₁ W.b₂ W.hb) (fr.k_pair_independent hI W.b₂ W.b₁ W.hb.symm)
    ((fr.k_miss_dot W.b₁ j).mp W.missed₁) ((fr.k_miss_dot W.b₂ j).mp W.missed₂)
    (fr.k_hit_dot W.b₁ W.c' W.hit₁) (fr.k_hit_dot W.b₂ W.c' W.hit₂)
    (F.supports k W.b₁) (F.supports k W.b₂) hK1.2.2 hK2.2.2 hG3 hH3 hGH hX
    W.gA W.gC W.hA W.hC W.hgAC W.hhAC W.hgAB W.hgCB W.hhAB W.hhCB (hA.symm ▸ W.hgA) (hA.symm ▸ W.hhA)
    (hD'.2.2.symm ▸ W.hgC) (hD'.2.2.symm ▸ W.hhC) hI7 hU

end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.strict_twoMiss_actual

/- SOURCE PhysicalForcedEight.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

/-- The inferred seven-plane predicate and one forced propagation label
certify the full saturated physical plane once exact seven was excluded.
In particular no entirely unassigned label lies in this plane. -/
theorem forced_eight_all_assigned (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (h7:physicalSeven (F.literal hs) (3-k-d) d j=true)
    (hn1:(F.literal hs).actualCount (needPred (F.literal hs) (3-k-d) d j)=1)
    (hno7:(fr.Wplane j).card≠7):
    (fr.Wplane j).card=8 ∧ ∀i∈fr.Wplane j,assigned s (F.label i)=true:=by
  classical
  let P:Finset I:=(F.literal hs).actualFilter (planePred s F.graph (3-k-d) d j)
  let N:Finset I:=(F.literal hs).actualFilter (needPred (F.literal hs) (3-k-d) d j)
  have hP7:P.card=7:=by
    unfold physicalSeven at h7;dsimp only at h7
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h7).1
  have hN1:N.card=1:=hn1
  have hsub:P⊆fr.Wplane j:=fr.literal_plane_subset hs j
  have hcap:=fr.Wplane_card hI j
  have hlen:=Finset.card_le_card hsub
  rw [hP7] at hlen
  have h8:(fr.Wplane j).card=8:=by omega
  have hnsub:N⊆fr.Wplane j:=by
    intro i hi;exact fr.need_in_Wplane hI hs j h8 i (Finset.mem_filter.mp hi).2.2
  have hd:Disjoint P N:=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hP:planePred s F.graph (3-k-d) d j (F.label i)=true:=(Finset.mem_filter.mp hi).2.2
    have hN:needPred (F.literal hs) (3-k-d) d j (F.label i)=true:=(Finset.mem_filter.mp hj).2.2
    unfold needPred at hN;rw [hP] at hN;simp at hN
  have hPN:(P∪N).card=8:=by rw [Finset.card_union_of_disjoint hd,hP7,hN1]
  have he:P∪N=fr.Wplane j:=Finset.eq_of_subset_of_card_le (Finset.union_subset hsub hnsub) (by omega)
  refine ⟨h8,?_⟩
  intro i hi
  rw [←he] at hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact (Finset.mem_filter.mp hi).2.1
  · exact (Finset.mem_filter.mp hi).2.1

/-- The two forced saturated eight-planes have different companion planes
and hence every entirely unassigned literal U is rank at most one. -/
theorem double_eight_unknown_rank_one (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j j':Fin (s.size d)) (hjj:j≠j')
    (h7:physicalSeven (F.literal hs) (3-k-d) d j=true)
    (h7':physicalSeven (F.literal hs) (3-k-d) d j'=true)
    (hn1:(F.literal hs).actualCount (needPred (F.literal hs) (3-k-d) d j)=1)
    (hn1':(F.literal hs).actualCount (needPred (F.literal hs) (3-k-d) d j')=1)
    (hno7:(fr.Wplane j).card≠7) (hno7':(fr.Wplane j').card≠7)
    (i:I) (hi:assigned s (F.label i)=false):Module.finrank K (fr.T.U i).mulVecLin.range≤1:=by
  obtain ⟨h8,hA⟩:=fr.forced_eight_all_assigned hI hs j h7 hn1 hno7
  obtain ⟨h8',hA'⟩:=fr.forced_eight_all_assigned hI hs j' h7' hn1' hno7'
  have hD:=fr.d_facts j;have hD':=fr.d_facts j'
  have hdisj:Disjoint (F.supports d j) (F.supports d j'):=F.disjoint d j j' fr.hd j.isLt j'.isLt (fun h=>hjj (Fin.ext h))
  rw [←hD.2.2,←hD'.2.2] at hdisj
  have hxD:∀u:Fin (s.size d),i∉activeSlice fr.T (Matrix.vecMulVec (fr.dcol u) (fr.drow u)):=by
    intro u hu
    rw [(fr.d_facts u).2.2] at hu
    have hlabel:labAt (F.label i) d=u.val:=(F.label_mem hs d u i fr.hd u.isLt).mpr hu
    have hhas:has s d (F.label i)=true:=by unfold has; rw [hlabel];exact decide_eq_true u.isLt
    have hp:assigned s (F.label i)=true:=by
      have hd:=fr.hd
      have hu:d=0∨d=1∨d=2:=by omega
      rcases hu with rfl|rfl|rfl <;> simp [assigned,hhas]
    rw [hi] at hp;contradiction
  exact two_saturated_companion_rank_one fr.minimal.1 hI (fr.dcol j) (fr.dcol j') (fr.drow j) (fr.drow j')
    hD.1 hD'.1 hD.2.1 hD'.2.1 (hD.2.2.symm ▸ (fr.atomD j j.isLt).1) (hD'.2.2.symm ▸ (fr.atomD j' j'.isLt).1)
    hdisj (fr.Wplane j) (fr.Wplane j') h8 h8' (fun l hl=>(fr.Wplane_mem l j).mp hl) (fun l hl=>(fr.Wplane_mem l j').mp hl)
    i (fun hh=>by have hz:=hA i hh;rw [hi] at hz;contradiction) (fun hh=>by have hz:=hA' i hh;rw [hi] at hz;contradiction) (hxD j) (hxD j')

end AnnPhysicalFrame
end M3Graph
#print axioms M3Graph.AnnPhysicalFrame.double_eight_unknown_rank_one

/- SOURCE PhysicalDoubleEightClosure.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem unassigned_of_no_atoms (hs:∀a<3,s.size a≤5) (i:I)
    (hD:∀G:Finset I,CAtom fr.T G→i∉G)
    (hA:∀G:Finset I,CAtom fr.T.rotate G→i∉G)
    (hK:∀G:Finset I,CAtom fr.T.rotate.rotate G→i∉G):assigned s (F.label i)=false:=by
  have hz:∀a<3,has s a (F.label i)=false:=by
    intro a ha
    by_contra hn
    have hb:has s a (F.label i)=true:=by simpa using hn
    have hi:labAt (F.label i) a<s.size a:=of_decide_eq_true hb
    have him:i∈F.supports a (labAt (F.label i) a):=(F.label_mem hs a (labAt (F.label i) a) i ha hi).mp rfl
    by_cases he:a=d
    · subst a;exact hD _ (fr.atomD _ hi) him
    · by_cases he':a=k
      · subst a;exact hK _ (fr.atomK _ hi) him
      · have hk:=fr.hk;have hd:=fr.hd;have hkd:=fr.hkd
        have ha':a=3-k-d:=by omega
        subst a;exact hA _ (fr.atomA _ hi) him
  simp [assigned,hz 0 (by decide),hz 1 (by decide),hz 2 (by decide)]

/-- Actual contradiction for two saturated eight-plane responses when the
selected A bank has exactly two atoms. The only remaining local hypothesis
is exclusion of each exact-seven geometric case; all rank and incidence
transfer is provided by exact native theorems. -/
theorem double_eight_false (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5)
    (ha2:s.size (3-k-d)=2)
    (hcover:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (j j':Fin (s.size d)) (hjj:j≠j')
    (h7:physicalSeven (F.literal hs) (3-k-d) d j=true)
    (h7':physicalSeven (F.literal hs) (3-k-d) d j'=true)
    (hn1:(F.literal hs).actualCount (needPred (F.literal hs) (3-k-d) d j)=1)
    (hn1':(F.literal hs).actualCount (needPred (F.literal hs) (3-k-d) d j')=1)
    (hno7:(fr.Wplane j).card≠7) (hno7':(fr.Wplane j').card≠7):False:=by
  classical
  let a:=3-k-d
  have ha:a<3:=fr.other_lt
  let G:=F.supports a 0
  let H:=F.supports a 1
  have h0:0<s.size a:=by dsimp [a];omega
  have h1:1<s.size a:=by dsimp [a];omega
  have hG:CAtom fr.T.rotate G:=fr.atomA 0 h0
  have hH:CAtom fr.T.rotate H:=fr.atomA 1 h1
  have hdisj:Disjoint G H:=F.disjoint a 0 1 ha h0 h1 (by decide)
  have hall:∀J:Finset I,CAtom fr.T.rotate J→J=G∨J=H:=by
    intro J hJ
    obtain ⟨l,hl,he⟩:=hcover J hJ
    have he':l=0∨l=1:=by omega
    rcases he' with rfl|rfl
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  obtain ⟨i,hr,hD,hA,hK⟩:=split_two_A_atoms_has_unassigned_high fr.minimal.1 (by simp) (by simp) (by simp) hI G H hG hH hdisj hall
  have hi:=fr.unassigned_of_no_atoms hs i hD hA hK
  have hrank:=fr.double_eight_unknown_rank_one hI hs j j' hjj h7 h7' hn1 hn1' hno7 hno7' i hi
  rw [Matrix.finrank_range_mulVecLin] at hrank
  omega

end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.double_eight_false

/- SOURCE PhysicalSevenFrameGeometry.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- A nonzero extra W column cannot be proportional to a filled B pointbank. -/
theorem extra_W_not_B_col {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (t b z p:Fin 3→K) (ht:t≠0) (hb:b≠0)
    (G:Finset I) (hG:G=activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) (hG3:G.card=3)
    (e:I) (he:e∉G) (hW:T.W e=Matrix.vecMulVec z p):z∉K∙t:=by
  intro hzt
  have hbank:∀i∈G,T.W i∈pointBank t:=by
    intro i hi
    have hb:=rankOne_support3_bank h.1.rotate.rotate t b ht hb (by simp) (hG ▸ hG3)
    exact hb ▸ activeU_mem T.rotate.rotate _ i (hG ▸ hi)
  have heW:T.W e∈pointBank t:=by
    intro j
    rw [hW]
    have he:p j • z∈K∙t:=Submodule.smul_mem _ _ hzt
    convert he using 1
    funext l
    simp [Matrix.vecMulVec_apply,smul_eq_mul,mul_comm]
  have hc:=strong_pointCapacity h.1.rotate.rotate (by simp) (by simp) (by simp) hI t ht (insert e G)
    (fun i hi=>by rcases Finset.mem_insert.mp hi with rfl|hi
                  · exact heW
                  · exact hbank i hi)
  rw [Finset.card_insert_of_notMem he,hG3] at hc
  omega

/-- Two descriptions of a nonzero W outer product at an A/B shared label
identify the two W rows up to a nonzero scalar. -/
theorem shared_W_row_scale {T:Tape} (h:T.IsMinimal) (i:I) (w p t b:Fin 3→K) (ht:t≠0) (hp:p≠0)
    (hW:T.W i=Matrix.vecMulVec w p) (hW':T.W i=Matrix.vecMulVec t b):
    ∃θ:K,θ≠0∧T.W i=Matrix.vecMulVec t (θ • p):=by
  classical
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hp
  let θ:=b j/(p j)
  have hw:θ • t=w:=by
    funext l
    have he:=congrFun (congrFun (hW.symm.trans hW') l) j
    change w l*p j=t l*b j at he
    change θ*t l=w l
    dsimp [θ]
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff hj).mpr
    simpa [mul_comm] using he.symm
  have hwne:w≠0:=by
    intro he
    have hz:=minimal_U_nonzero (minimal_rotate (minimal_rotate h)) i
    change T.W i≠0 at hz
    exact hz (by rw [hW,he,Matrix.zero_vecMulVec])
  have hθ:θ≠0:=by intro he;rw [he,zero_smul] at hw;exact hwne hw.symm
  refine ⟨θ,hθ,?_⟩
  rw [hW,←hw]
  ext l j;change (θ*t l)*p j=t l*(θ*p j);ring

/-- Two independent columns in a physical annihilator plane span it,
with explicit two-coordinate decomposition for an additional column. -/
theorem extra_col_two_coordinates (s t u z:Fin 3→K) (hs:s≠0)
    (ht:dotProduct s t=0) (hu:dotProduct s u=0) (hz:dotProduct s z=0)
    (hli:LinearIndependent K (![t,u]:Fin 2→Fin 3→K)) (hzu:z∉K∙u):
    ∃c₁ c₂:K,c₁≠0∧z=c₁ • t+c₂ • u:=by
  classical
  let B:=Submodule.span K (Set.range (![t,u]:Fin 2→Fin 3→K))
  let H:Submodule K (Fin 3→K):=(dotLin s).ker
  have he:B=H:=Submodule.eq_of_le_of_finrank_le (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact LinearMap.mem_ker.mpr ht
    · exact LinearMap.mem_ker.mpr hu) (by
    have hB:Module.finrank K B=2:=by unfold B;rw [finrank_span_eq_card hli,Fintype.card_fin]
    rw [hB,normal_ker_dim2 s hs])
  have hzB:z∈B:=he.symm ▸ (LinearMap.mem_ker.mpr hz : z∈H)
  obtain ⟨v,hv⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hzB
  let c₁:=v 0
  let c₂:=v 1
  have hv':c₁ • t+c₂ • u=z:=by
    simpa [Fin.sum_univ_two,c₁,c₂] using hv
  have hc₁:c₁≠0:=by
    intro hh
    rw [hh,zero_smul,zero_add] at hv'
    exact hzu (Submodule.mem_span_singleton.mpr ⟨c₂,hv'⟩)
  exact ⟨c₁,c₂,hc₁,hv'.symm⟩
end M3Graph

#print axioms M3Graph.extra_W_not_B_col
#print axioms M3Graph.shared_W_row_scale
#print axioms M3Graph.extra_col_two_coordinates

/- SOURCE PhysicalSevenOneActual.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem exact7_one_extra_actual (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (h7:(fr.Wplane j).card=7)
    (hcover:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (W:OneExtraWitness F (3-k-d) k d j)
    (hW:W.plane=(F.literal hs).actualFilter (planePred s F.graph (3-k-d) d j))
    (hcard:(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)=7):False:=by
  classical
  have ha:=fr.other_lt;have hd:=fr.hd
  have hP:W.plane=fr.Wplane j:=by
    apply Finset.eq_of_subset_of_card_le
    · rw [hW];exact fr.literal_plane_subset hs j
    · rw [hW,h7]
      change 7≤(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)
      omega
  have heP:W.e∈fr.Wplane j:=by rw [←hP,W.plane_eq];simp
  have hX:∀G:Finset I,CAtom fr.T.rotate G→W.X∉G:=by
    intro G hG
    obtain ⟨i,hi,he⟩:=hcover G hG
    rw [←he]
    exact W.X_noA i hi
  have hD:=fr.d_facts j
  have hK₁:=fr.k_facts W.b₁;have hK₂:=fr.k_facts W.b₂
  let G:=F.supports k W.b₁
  let H:=F.supports k W.b₂
  have hG3:G.card=3:=(fr.atomK W.b₁ W.b₁.isLt).1
  have hH3:H.card=3:=(fr.atomK W.b₂ W.b₂.isLt).1
  have hdis:Disjoint G H:=F.disjoint k W.b₁ W.b₂ fr.hk W.b₁.isLt W.b₂.isLt (fun h=>W.hb (Fin.ext h))
  let t:=fr.kcol W.b₁
  let u:=fr.kcol W.b₂
  let b₁:=fr.krow W.b₁
  let b₂:=fr.krow W.b₂
  have htu:=fr.k_pair_independent hI W.b₁ W.b₂ W.hb
  have hut:=fr.k_pair_independent hI W.b₂ W.b₁ W.hb.symm
  have htU:t∉K∙u:=by
    intro h
    obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h
    exact (linearIndependent_fin2.mp htu).2 z hz
  have huT:u∉K∙t:=by
    intro h
    obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h
    exact (linearIndependent_fin2.mp hut).2 z hz
  have htker:dotProduct (fr.drow j) t=0:=(fr.k_miss_dot W.b₁ j).mp W.missed₁
  have huker:dotProduct (fr.drow j) u=0:=(fr.k_miss_dot W.b₂ j).mp W.missed₂
  obtain ⟨hA3,q,p,hq,hp,hA⟩:=fr.atomA W.i W.i.isLt
  have hA3':(activeSlice fr.T.rotate (Matrix.vecMulVec q p)).card=3:=hA.symm ▸ hA3
  obtain ⟨v,w,hvw,hrec⟩:=rankOne_support3_reciprocal fr.minimal.1.rotate q p hq hp (by simp) hA3'
  let e':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q p)}:=⟨W.e,hA.symm ▸ W.e_A⟩
  let k':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q p)}:=⟨W.k,hA.symm ▸ W.k_A⟩
  have he'k':e'≠k':=by
    intro he
    have heq:W.e=W.k:=congrArg Subtype.val he
    exact W.e_noB (Finset.mem_union.mpr (Or.inl (heq.symm ▸ W.k_B)))
  have hW_e:fr.T.W W.e=Matrix.vecMulVec (w e') p:=(hvw e').2
  have hW_k:fr.T.W W.k=Matrix.vecMulVec (w k') p:=(hvw k').2
  have hV_e:fr.T.V W.e=Matrix.vecMulVec q (v e'):=(hvw e').1
  have hV_k:fr.T.V W.k=Matrix.vecMulVec q (v k'):=(hvw k').1
  have hvw':LinearIndependent K (![v e',v k']:Fin 2→Fin 3→K):=
    reciprocal_pair_independent v w (fun z=>fr.T.rotate.gamma (Matrix.vecMulVec q p) z) hrec e' k' he'k'
  have hGbank:=rankOne_support3_bank fr.minimal.1.rotate.rotate t b₁ hK₁.1 hK₁.2.1 (by simp) (hK₁.2.2.symm ▸ hG3)
  obtain ⟨p',hp'⟩:=pointBank_outer_exists t (fr.T.W W.k) (hGbank ▸ activeU_mem fr.T.rotate.rotate _ W.k (hK₁.2.2.symm ▸ W.k_B))
  obtain ⟨θ,hθ,hW_k'⟩:=shared_W_row_scale fr.minimal W.k (w k') p t p' hK₁.1 hp hW_k hp'
  have hzker:dotProduct (fr.drow j) (w e')=0:=by
    have he: wRow fr.T (fr.drow j) W.e=0:=(fr.Wplane_mem W.e j).mp heP
    rw [wRow_outer fr.T _ _ _ _ hW_e] at he
    exact (smul_eq_zero.mp he).resolve_right hp
  have hzU:=extra_W_not_B_col fr.minimal hI u b₂ (w e') p hK₂.1 hK₂.2.1 H hK₂.2.2.symm hH3 W.e
    (fun he=>W.e_noB (Finset.mem_union.mpr (Or.inr he))) hW_e
  obtain ⟨c₁,c₂,hc₁,hz⟩:=extra_col_two_coordinates (fr.drow j) t u (w e') hD.2.1 htker huker hzker htu hzU
  exact exact_seven_one_extra fr.minimal hI (fr.dcol j) (fr.drow j) hD.1 hD.2.1
    (hD.2.2.symm ▸ (fr.atomD j j.isLt).1) (fr.Wplane j) h7
    (fun i hi=>(fr.Wplane_mem i j).mp hi) (fun i hi hn=>hi ((fr.Wplane_mem i j).mpr hn))
    W.X (hD.2.2.symm ▸ W.X_C) hX t u b₁ b₂ (w e') hK₁.1 hK₁.2.1 hK₂.1 hK₂.2.1 htU huT c₁ c₂ hc₁ hz
    G H hK₁.2.2.symm hK₂.2.2.symm hG3 hH3 hdis W.k W.e W.k_B W.e_noB
    (hP.symm.trans W.plane_eq) q p (v e') (v k') hq hp hA3' θ hθ hW_k' hW_e hV_e hV_k hvw'
end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.exact7_one_extra_actual

/- SOURCE PhysicalSevenFourActual.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem exact7_four_extras_actual (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (h7:(fr.Wplane j).card=7)
    (hcover:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (W:FourExtraWitness F (3-k-d) k d j)
    (hW:W.plane=(F.literal hs).actualFilter (planePred s F.graph (3-k-d) d j))
    (hcard:(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)=7):False:=by
  classical
  have hP:W.plane=fr.Wplane j:=by
    apply Finset.eq_of_subset_of_card_le
    · rw [hW];exact fr.literal_plane_subset hs j
    · rw [hW,h7]
      change 7≤(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)
      omega
  have hX:∀G:Finset I,CAtom fr.T.rotate G→W.X∉G:=by
    intro G hG
    obtain ⟨i,hi,he⟩:=hcover G hG
    rw [←he];exact W.X_noA i hi
  have hD:=fr.d_facts j
  have hB:=fr.k_facts W.b₀
  let t:=fr.kcol W.b₀
  let b:=fr.krow W.b₀
  let G:=F.supports k W.b₀
  have hG3:G.card=3:=(fr.atomK W.b₀ W.b₀.isLt).1
  obtain ⟨hA3,q₁,p₁,hq₁,hp₁,hA₁⟩:=fr.atomA W.i W.i.isLt
  obtain ⟨hA3',q₂,p₂,hq₂,hp₂,hA₂⟩:=fr.atomA W.i' W.i'.isLt
  have hA₁3:(activeSlice fr.T.rotate (Matrix.vecMulVec q₁ p₁)).card=3:=hA₁.symm ▸ hA3
  have hA₂3:(activeSlice fr.T.rotate (Matrix.vecMulVec q₂ p₂)).card=3:=hA₂.symm ▸ hA3'
  have hdis:Disjoint (F.supports (3-k-d) W.i) (F.supports (3-k-d) W.i'):=
    F.disjoint (3-k-d) W.i W.i' fr.other_lt W.i.isLt W.i'.isLt (fun h=>W.hii' (Fin.ext h))
  rw [←hA₁,←hA₂] at hdis
  have hli:=disjoint_atom_rows_independent fr.minimal.1.rotate (exact_point_capacity3 fr.minimal.1.rotate.reverse.rotate hI)
    (by simp) q₁ q₂ p₁ p₂ hq₁ hq₂ hp₁ hp₂ hA₁3 hA₂3 hdis
  have hli':=disjoint_atom_rows_independent fr.minimal.1.rotate (exact_point_capacity3 fr.minimal.1.rotate.reverse.rotate hI)
    (by simp) q₂ q₁ p₂ p₁ hq₂ hq₁ hp₂ hp₁ hA₂3 hA₁3 hdis.symm
  have h12:p₁∉K∙p₂:=by
    intro h;obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h
    exact (linearIndependent_fin2.mp hli).2 z hz
  have h21:p₂∉K∙p₁:=by
    intro h;obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h
    exact (linearIndependent_fin2.mp hli').2 z hz
  obtain ⟨v₁,w₁,hvw₁,hrec₁⟩:=rankOne_support3_reciprocal fr.minimal.1.rotate q₁ p₁ hq₁ hp₁ (by simp) hA₁3
  obtain ⟨v₂,w₂,hvw₂,hrec₂⟩:=rankOne_support3_reciprocal fr.minimal.1.rotate q₂ p₂ hq₂ hp₂ (by simp) hA₂3
  let e':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q₁ p₁)}:=⟨W.e,hA₁.symm ▸ W.e_A⟩
  let f':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q₁ p₁)}:=⟨W.f,hA₁.symm ▸ W.f_A⟩
  let g':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q₂ p₂)}:=⟨W.g,hA₂.symm ▸ W.g_A⟩
  let k':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q₂ p₂)}:=⟨W.k,hA₂.symm ▸ W.k_A⟩
  have hef:e'≠f':=fun h=>W.hef (congrArg Subtype.val h)
  have hgk:g'≠k':=fun h=>W.hgk (congrArg Subtype.val h)
  have hW₁:fr.T.W W.e=Matrix.vecMulVec (w₁ e') p₁:=(hvw₁ e').2
  have hW₂:fr.T.W W.f=Matrix.vecMulVec (w₁ f') p₁:=(hvw₁ f').2
  have hW₃:fr.T.W W.g=Matrix.vecMulVec (w₂ g') p₂:=(hvw₂ g').2
  have hW₄:fr.T.W W.k=Matrix.vecMulVec (w₂ k') p₂:=(hvw₂ k').2
  have hw₁:=extra_W_not_B_col fr.minimal hI t b (w₁ e') p₁ hB.1 hB.2.1 G hB.2.2.symm hG3 W.e W.e_noB hW₁
  have hw₂:=extra_W_not_B_col fr.minimal hI t b (w₁ f') p₁ hB.1 hB.2.1 G hB.2.2.symm hG3 W.f W.f_noB hW₂
  have hw₃:=extra_W_not_B_col fr.minimal hI t b (w₂ g') p₂ hB.1 hB.2.1 G hB.2.2.symm hG3 W.g W.g_noB hW₃
  have hw₄:=extra_W_not_B_col fr.minimal hI t b (w₂ k') p₂ hB.1 hB.2.1 G hB.2.2.symm hG3 W.k W.k_noB hW₄
  let γ₁:=fun z:{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q₁ p₁)}=>fr.T.rotate.gamma (Matrix.vecMulVec q₁ p₁) z
  let γ₂:=fun z:{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec q₂ p₂)}=>fr.T.rotate.gamma (Matrix.vecMulVec q₂ p₂) z
  exact exact_seven_four_extras fr.minimal hI (fr.dcol j) (fr.drow j) hD.1 hD.2.1
    (hD.2.2.symm ▸ (fr.atomD j j.isLt).1) (fr.Wplane j) h7
    (fun i hi=>(fr.Wplane_mem i j).mp hi) (fun i hi hn=>hi ((fr.Wplane_mem i j).mpr hn))
    W.X (hD.2.2.symm ▸ W.X_C) hX t b hB.1 hB.2.1 G hB.2.2.symm hG3
    W.e W.f W.g W.k W.hef W.hgk (hP.symm.trans W.plane_eq)
    q₁ p₁ q₂ p₂ (w₁ e') (w₁ f') (w₂ g') (w₂ k') (v₁ e') (v₁ f') (v₂ g') (v₂ k')
    hq₁ hp₁ hq₂ hp₂ h12 h21 hA₁3 hA₂3 hW₁ hW₂ hW₃ hW₄ hw₁ hw₂ hw₃ hw₄
    (hvw₁ e').1 (hvw₁ f').1 (hvw₂ g').1 (hvw₂ k').1
    (reciprocal_pair_independent v₁ w₁ γ₁ hrec₁ e' f' hef) (reciprocal_pair_independent v₁ w₁ γ₁ hrec₁ f' e' hef.symm)
    (reciprocal_pair_independent v₂ w₂ γ₂ hrec₂ g' k' hgk) (reciprocal_pair_independent v₂ w₂ γ₂ hrec₂ k' g' hgk.symm)
end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.exact7_four_extras_actual

/- SOURCE PhysicalSevenDispatch.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

/-- The inferred seven-plane condition has exactly three mutually exhaustive
physical configurations. The all-A-covered four-extras branch is supplied
by the separate uniform local theorem, while both non-A-covered branches
are derived from their literal station frames here. -/
theorem seven_no_exact (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (hcover:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (huniform:(fr.Wplane j).card=7→
      (F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)=7→
      (F.literal hs).actualAny (ownXPred s (3-k-d) d j)=false→
      Signal.bmissCount Ops.bool s (keyEdges s F.graph) (3-k-d) d j 1=true→
      (F.literal hs).actualCount (extraPred s F.graph (3-k-d) d j)=4→
      physicalExtraAxes (F.literal hs) (3-k-d) d j 3=true→False)
    (h7:physicalSeven (F.literal hs) (3-k-d) d j=true):(fr.Wplane j).card≠7:=by
  intro hcard
  let a:=3-k-d
  let L:=F.literal hs
  have ha:a<3:=fr.other_lt;have hd:=fr.hd;have hac:=fr.other_ne_d
  unfold physicalSeven at h7
  dsimp only at h7
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h7
  obtain ⟨hP,hcase⟩:=h7
  rcases hcase with hOne|hFour
  · obtain ⟨hX,hm,he,hsame⟩:=hOne
    obtain ⟨W,hW⟩:=F.one_extra_witness hs a d ha hd hac j hX hm he hsame
    have hb:3-a-d=k:=fr.other_axis_arith
    generalize eqb:(3-a-d)=b at W hW
    have hb':b=k:=eqb.symm.trans hb
    clear eqb
    subst b
    exact fr.exact7_one_extra_actual hI hs j hcard hcover W hW hP
  · obtain ⟨hm,he,hcase⟩:=hFour
    rcases hcase with htwo|hthree
    · obtain ⟨hX,hgroup⟩:=htwo
      obtain ⟨W,hW⟩:=F.four_extra_witness hs a d ha hd hac j hX hm he hgroup
      have hb:3-a-d=k:=fr.other_axis_arith
      generalize eqb:(3-a-d)=b at W hW
      have hb':b=k:=eqb.symm.trans hb
      clear eqb
      subst b
      exact fr.exact7_four_extras_actual hI hs j hcard hcover W hW hP
    · exact huniform hcard hP (by simpa using hthree.1) hm he hthree.2
end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.seven_no_exact

/- SOURCE PhysicalUniformFrame.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- Independent old A row directions can be isolated by native rank-one
probes with normalized dot evaluations. -/
theorem triple_dual_probes (p:Fin 3→Fin 3→K) (hli:LinearIndependent K p):
    ∃A:Fin 3→Fin 3→K,∀i j,dotProduct (p j) (A i)=if i=j then 1 else 0:=by
  classical
  have h (i:Fin 3):∃a:Fin 3→K,∀j,dotProduct (p j) a=if i=j then 1 else 0:=by
    obtain ⟨f,hf⟩:=linear_interpolate (Y:=K) hli (fun j=>if i=j then 1 else 0)
    obtain ⟨a,ha⟩:=dotLin_surjective f
    refine ⟨a,fun j=>?_⟩
    rw [dotProduct_comm]
    exact (LinearMap.congr_fun ha (p j)).trans (hf j)
  choose A hA using h
  exact ⟨A,hA⟩

/-- Reciprocal second held column factors are independent in either order. -/
theorem reciprocal_dual_pair_independent {G:Finset I} (b d:G→Fin 3→K) (g:G→K)
    (h:∀i j,g i*dotProduct (d i) (b j)=if i=j then 1 else 0) (i j:G) (hn:i≠j):
    LinearIndependent K (![d i,d j]:Fin 2→Fin 3→K):=by
  classical
  have hdiag:∀l,g l*dotProduct (d l) (b l)=1:=fun l=>by simpa using h l l
  have hoff:dotProduct (d j) (b i)=0:=by
    have hne:g j≠0:=fun he=>by have hh:=hdiag j;rw [he,zero_mul] at hh;exact zero_ne_one hh
    exact (mul_eq_zero.mp (by simpa [hn.symm] using h j i)).resolve_left hne
  have hdj:d j≠0:=by
    intro he;have hh:=hdiag j;rw [he,zero_dotProduct,mul_zero] at hh;exact zero_ne_one hh
  apply linearIndependent_fin2.mpr
  refine ⟨hdj,?_⟩
  intro c he
  change c • d j=d i at he
  have hh:=hdiag i
  have hz:dotProduct (d i) (b i)=0:=by
    rw [←he,smul_dotProduct,hoff,smul_zero]
  rw [hz,mul_zero] at hh
  exact zero_ne_one hh

/-- A rank-one matrix with nonzero physical column and row has a nonzero
W probe along any prescribed dual row selector, after choosing one
nonzero column coordinate. -/
theorem one_outer_probe (c p a:Fin 3→K) (hc:c≠0) (hpa:dotProduct p a=1):
    ∃r:Fin 3→K,dotProduct r c≠0:=by
  classical
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord hc
  exact ⟨Pi.single j 1,by simpa [dotProduct,Pi.single_apply,ite_mul] using hj⟩
end M3Graph

#print axioms M3Graph.triple_dual_probes
#print axioms M3Graph.reciprocal_dual_pair_independent

/- SOURCE PhysicalUniformActual.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem exact7_uniform_actual (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (h7:(fr.Wplane j).card=7)
    (hcover:∀G:Finset I,CAtom fr.T.rotate.rotate G→∃i,i<s.size k∧F.supports k i=G)
    (W:UniformExtraWitness F (3-k-d) k d j)
    (hW:W.plane=(F.literal hs).actualFilter (planePred s F.graph (3-k-d) d j))
    (hWX:W.X=(F.literal hs).actualFilter (extraPred s F.graph (3-k-d) d j))
    (hcard:(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)=7):False:=by
  classical
  let a:=3-k-d
  let idx:Fin 3→Fin (s.size a):=![W.i₀,W.i₁,W.i₂]
  have hidx:Function.Injective idx:=by intro i j h;fin_cases i <;>fin_cases j <;>simp_all [idx,W.h01,W.h02,W.h12,eq_comm]
  let A:=fun u:Fin 3=>F.supports a (idx u)
  have hAinj:Function.Injective A:=fun i j he=>hidx (fr.station_inj a fr.other_lt (idx i) (idx j) he)
  choose q p hq hp hqp using (fun u:Fin 3=>(fr.atomA (idx u) (idx u).isLt).2)
  have hA3:∀u,(A u).card=3:=fun u=>(fr.atomA (idx u) (idx u).isLt).1
  have h3:∀u,(activeSlice fr.T.rotate (Matrix.vecMulVec (q u) (p u))).card=3:=fun u=>(hqp u).symm ▸ hA3 u
  have hli:=three_atom_rows_independent (minimal_rotate fr.minimal) (by simp)
    (exact_point_capacity3 fr.minimal.1.rotate.reverse.rotate hI) (exact_plane_capacity8 fr.minimal.1.rotate.reverse.rotate hI)
    A hAinj q p hq hp hA3 hqp
  obtain ⟨dual,hdual⟩:=triple_dual_probes p hli
  obtain ⟨v₀,w₀,hvw₀,hrec₀⟩:=rankOne_support3_reciprocal fr.minimal.1.rotate (q 0) (p 0) (hq 0) (hp 0) (by simp) (h3 0)
  obtain ⟨v₁,w₁,hvw₁,hrec₁⟩:=rankOne_support3_reciprocal fr.minimal.1.rotate (q 1) (p 1) (hq 1) (hp 1) (by simp) (h3 1)
  obtain ⟨v₂,w₂,hvw₂,hrec₂⟩:=rankOne_support3_reciprocal fr.minimal.1.rotate (q 2) (p 2) (hq 2) (hp 2) (by simp) (h3 2)
  let g':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec (q 0) (p 0))}:=⟨W.g,(hqp 0).symm ▸ W.g_A⟩
  let k':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec (q 0) (p 0))}:=⟨W.k,(hqp 0).symm ▸ W.k_A⟩
  let e':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec (q 1) (p 1))}:=⟨W.e,(hqp 1).symm ▸ W.e_A⟩
  let f':{i // i∈activeSlice fr.T.rotate (Matrix.vecMulVec (q 2) (p 2))}:=⟨W.f,(hqp 2).symm ▸ W.f_A⟩
  have hdis01:Disjoint (A 0) (A 1):=F.disjoint a W.i₀ W.i₁ fr.other_lt W.i₀.isLt W.i₁.isLt (fun h=>W.h01 (Fin.ext h))
  have hdis02:Disjoint (A 0) (A 2):=F.disjoint a W.i₀ W.i₂ fr.other_lt W.i₀.isLt W.i₂.isLt (fun h=>W.h02 (Fin.ext h))
  have hge:W.g≠W.e:=fun h=>Finset.disjoint_left.mp hdis01 W.g_A (h.symm ▸ W.e_A)
  have hgf:W.g≠W.f:=fun h=>Finset.disjoint_left.mp hdis02 W.g_A (h.symm ▸ W.f_A)
  have hke:W.k≠W.e:=fun h=>Finset.disjoint_left.mp hdis01 W.k_A (h.symm ▸ W.e_A)
  have hkf:W.k≠W.f:=fun h=>Finset.disjoint_left.mp hdis02 W.k_A (h.symm ▸ W.f_A)
  let c:I→Fin 3→K:=fun i=>if i=W.g then w₀ g' else if i=W.k then w₀ k' else if i=W.e then w₁ e' else w₂ f'
  let r:I→Fin 3→K:=fun i=>if i=W.g ∨ i=W.k then p 0 else if i=W.e then p 1 else p 2
  have hcG:c W.g=w₀ g':=by simp [c]
  have hcK:c W.k=w₀ k':=by simp [c,W.hgk.symm]
  have hcE:c W.e=w₁ e':=by simp [c,hge.symm,hke.symm]
  have hcF:c W.f=w₂ f':=by simp [c,hgf.symm,hkf.symm,W.hef.symm]
  have hrG:r W.g=p 0:=by simp [r]
  have hrK:r W.k=p 0:=by simp [r]
  have hrE:r W.e=p 1:=by simp [r,hge.symm,hke.symm]
  have hrF:r W.f=p 2:=by simp [r,hgf.symm,hkf.symm,W.hef.symm]
  have hWlit:∀i∈W.X,fr.T.W i=Matrix.vecMulVec (c i) (r i):=by
    intro i hi
    rw [W.Xeq] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [hcG,hrG];exact (hvw₀ g').2
    · rw [hcK,hrK];exact (hvw₀ k').2
    · rw [hcE,hrE];exact (hvw₁ e').2
    · rw [hcF,hrF];exact (hvw₂ f').2
  have heX:W.e∈W.X:=by simp [W.Xeq]
  have hfX:W.f∈W.X:=by simp [W.Xeq]
  have hothersE:∀i∈W.X,i≠W.e→dotProduct (r i) (dual 1)=0:=by
    intro i hi hn
    rw [W.Xeq] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [hrG];simpa using hdual 1 0
    · rw [hrK];simpa using hdual 1 0
    · exact False.elim (hn rfl)
    · rw [hrF];simpa using hdual 1 2
  have hothersF:∀i∈W.X,i≠W.f→dotProduct (r i) (dual 2)=0:=by
    intro i hi hn
    rw [W.Xeq] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [hrG];simpa using hdual 2 0
    · rw [hrK];simpa using hdual 2 0
    · rw [hrE];simpa using hdual 2 1
    · exact False.elim (hn rfl)
  have hD:=fr.d_facts j
  have hB:=fr.k_facts W.b₀
  let t:=fr.kcol W.b₀
  let b:=fr.krow W.b₀
  let G:=F.supports k W.b₀
  have hG3:G.card=3:=(fr.atomK W.b₀ W.b₀.isLt).1
  have hce:=extra_W_not_B_col fr.minimal hI t b (c W.e) (r W.e) hB.1 hB.2.1 G hB.2.2.symm hG3 W.e
    (fun h=>Finset.disjoint_left.mp W.XnoB h heX) (hWlit W.e heX)
  have hcf:=extra_W_not_B_col fr.minimal hI t b (c W.f) (r W.f) hB.1 hB.2.1 G hB.2.2.symm hG3 W.f
    (fun h=>Finset.disjoint_left.mp W.XnoB h hfX) (hWlit W.f hfX)
  have hrest:∀i∈W.X,i≠W.e→i≠W.f→ r i∈(K∙p 0):=by
    intro i hi he hf
    rw [W.Xeq] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · rw [hrG];exact Submodule.mem_span_singleton_self _
    · rw [hrK];exact Submodule.mem_span_singleton_self _
    · exact False.elim (he rfl)
    · exact False.elim (hf rfl)
  have hdA:Disjoint G (A 0):=by
    rw [show A 0=F.supports a W.i₀ from rfl,W.A0eq]
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact Finset.disjoint_left.mp W.XnoB hi (by simp [W.Xeq])
    · exact Finset.disjoint_left.mp W.XnoB hi (by simp [W.Xeq])
    · exact Finset.disjoint_left.mp ((fr.edgeMiss k d W.b₀ j fr.hk fr.hd fr.hkd W.b₀.isLt j.isLt).mp W.missed) hi W.z_C
  have hA:∀i∈A 0,(fr.T.W i).transpose∈pointBank (p 0):=by
    intro i hi
    exact rankOne_support3_transpose_bank fr.minimal.1.rotate (q 0) (p 0) (hq 0) (hp 0) (by simp) (h3 0) i ((hqp 0).symm ▸ hi)
  have hcn:∀i∈W.X,c i≠0:=by
    intro i hi hn
    have hne:=minimal_U_nonzero (minimal_rotate (minimal_rotate fr.minimal)) i
    change fr.T.W i≠0 at hne
    exact hne (by rw [hWlit i hi,hn,Matrix.zero_vecMulVec])
  have hgw:LinearIndependent K (![c W.g,c W.k]:Fin 2→Fin 3→K):=by
    rw [hcG,hcK]
    exact reciprocal_dual_pair_independent v₀ w₀ (fun z=>fr.T.rotate.gamma (Matrix.vecMulVec (q 0) (p 0)) z) hrec₀ g' k' (fun h=>W.hgk (congrArg Subtype.val h))
  have hkw:LinearIndependent K (![c W.k,c W.g]:Fin 2→Fin 3→K):=by
    rw [hcG,hcK]
    exact reciprocal_dual_pair_independent v₀ w₀ (fun z=>fr.T.rotate.gamma (Matrix.vecMulVec (q 0) (p 0)) z) hrec₀ k' g' (fun h=>W.hgk (congrArg Subtype.val h).symm)
  have hgn:c W.g∉K∙c W.k:=by intro h;obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h;exact (linearIndependent_fin2.mp hgw).2 z hz
  have hkn:c W.k∉K∙c W.g:=by intro h;obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp h;exact (linearIndependent_fin2.mp hkw).2 z hz
  have hgX:W.g∈W.X:=by simp [W.Xeq]
  have hkX:W.k∈W.X:=by simp [W.Xeq]
  obtain ⟨sg,hsgk,hsgg⟩:=separator_line (c W.k) (c W.g) (hcn W.k hkX) hgn
  obtain ⟨sk,hskg,hskk⟩:=separator_line (c W.g) (c W.k) (hcn W.g hgX) hkn
  obtain ⟨se,hse⟩:=one_outer_probe (c W.e) (r W.e) (dual 1) (hcn W.e heX) (by rw [hrE];simpa using hdual 1 1)
  obtain ⟨sf,hsf⟩:=one_outer_probe (c W.f) (r W.f) (dual 2) (hcn W.f hfX) (by rw [hrF];simpa using hdual 2 2)
  have hiso:∀i∈W.X,∃a s:Fin 3→K,dotProduct (wRow fr.T s i) a≠0 ∧∀l∈W.X,l≠i→dotProduct (wRow fr.T s l) a=0:=by
    intro i hi
    have hi0:=hi
    rw [W.Xeq] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · refine ⟨dual 0,sg,?_ ,?_⟩
      · rw [wRow_outer fr.T _ _ _ _ (hWlit W.g hgX),smul_dotProduct,hrG]
        simpa [hdual] using hsgg
      · intro l hl hn
        rw [wRow_outer fr.T _ _ _ _ (hWlit l hl),smul_dotProduct]
        rw [W.Xeq] at hl;simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl|rfl|rfl
        · exact False.elim (hn rfl)
        · simp [hsgk]
        · simp [hrE,hdual]
        · simp [hrF,hdual]
    · refine ⟨dual 0,sk,?_ ,?_⟩
      · rw [wRow_outer fr.T _ _ _ _ (hWlit W.k hkX),smul_dotProduct,hrK]
        simpa [hdual] using hskk
      · intro l hl hn
        rw [wRow_outer fr.T _ _ _ _ (hWlit l hl),smul_dotProduct]
        rw [W.Xeq] at hl;simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with rfl|rfl|rfl|rfl
        · simp [hskg]
        · exact False.elim (hn rfl)
        · simp [hrE,hdual]
        · simp [hrF,hdual]
    · refine ⟨dual 1,se,?_ ,?_⟩
      · rw [wRow_outer fr.T _ _ _ _ (hWlit W.e heX),smul_dotProduct,hrE];simpa [hdual] using hse
      · intro l hl hn
        rw [wRow_outer fr.T _ _ _ _ (hWlit l hl),smul_dotProduct,hothersE l hl hn,smul_zero]
    · refine ⟨dual 2,sf,?_ ,?_⟩
      · rw [wRow_outer fr.T _ _ _ _ (hWlit W.f hfX),smul_dotProduct,hrF];simpa [hdual] using hsf
      · intro l hl hn
        rw [wRow_outer fr.T _ _ _ _ (hWlit l hl),smul_dotProduct,hothersF l hl hn,smul_zero]
  have hP:W.plane=fr.Wplane j:=by
    apply Finset.eq_of_subset_of_card_le
    · rw [hW];exact fr.literal_plane_subset hs j
    · rw [hW,h7]
      change 7≤(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)
      omega
  have hU:G∪W.X=fr.Wplane j:=W.plane_eq.symm.trans hP
  obtain ⟨t',b',ht',hb',hAtom,hsubset⟩:=exact_uniform_one_miss_local fr.minimal.1 hI (fr.dcol j) (fr.drow j) hD.1 hD.2.1
    (hD.2.2.symm ▸ (fr.atomD j j.isLt).1) t b hB.1 hB.2.1 ((fr.k_miss_dot W.b₀ j).mp W.missed)
    G W.X hB.2.2 hG3 W.X4 W.XnoB
    (fun i hi=>(fr.Wplane_mem i j).mp (hU ▸ hi)) (fun i hi hz=> (Finset.mem_sdiff.mp hi).2 (hU.symm ▸ (fr.Wplane_mem i j).mpr hz))
    c r hWlit W.e W.f heX hfX W.hef (dual 1) (dual 2) (by rw [hrE];simpa using hdual 1 1) (by rw [hrF];simpa using hdual 2 2)
    hothersE hothersF hce hcf (p 0) (hp 0) hrest (A 0) (hA3 0) hdA hA hiso
  obtain ⟨i,hi,he⟩:=hcover _ hAtom
  have hcard':0<(activeSlice fr.T.rotate.rotate (Matrix.vecMulVec t' b')).card:=by rw [hAtom.1];decide
  obtain ⟨l,hl⟩:=Finset.card_pos.mp hcard'
  have hlX:l∈W.X:=hsubset hl
  have hli:l∈F.supports k i:=he.symm ▸ hl
  have heP:l∈fr.Wplane j:=hU ▸ Finset.mem_union.mpr (Or.inr hlX)
  have hmiss:=fr.wrow_zero_k_miss l ⟨i,hi⟩ j hli ((fr.Wplane_mem l j).mp heP)
  rw [hWX] at hlX
  have hE:extraPred s F.graph a d j (F.label l)=true:=(Finset.mem_filter.mp hlX).2.2
  have hc:has s k (F.label l)=true:=decide_eq_true (((F.label_mem hs k i l fr.hk hi).mpr hli).symm ▸ hi)
  have hbmiss:bmissPred s F.graph a d j (F.label l)=true:=by
    unfold bmissPred
    rw [show 3-a-d=k from fr.other_axis_arith]
    simp [hc,(F.label_mem hs k i l fr.hk hi).mpr hli,hmiss]
  have hfalse:bmissPred s F.graph a d j (F.label l)=false:=by simpa using (Bool.and_eq_true_iff.mp hE).2
  simp [hbmiss] at hfalse
end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.exact7_uniform_actual

/- SOURCE PhysicalPlaneIntegration.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)
include fr

theorem seven_no_exact_all (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (hcoverA:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (hcoverB:∀G:Finset I,CAtom fr.T.rotate.rotate G→∃i,i<s.size k∧F.supports k i=G)
    (h7:physicalSeven (F.literal hs) (3-k-d) d j=true):(fr.Wplane j).card≠7:=by
  apply fr.seven_no_exact hI hs j hcoverA _ h7
  intro hcard hP hnot hm he hgroup
  obtain ⟨W,hW,hWX⟩:=F.uniform_extra_witness hs (3-k-d) d fr.other_lt fr.hd fr.other_ne_d j hm he hgroup
  have hb:3-(3-k-d)-d=k:=fr.other_axis_arith
  generalize eqb:(3-(3-k-d)-d)=b at W hW hWX
  have hb':b=k:=eqb.symm.trans hb
  clear eqb
  subst b
  exact fr.exact7_uniform_actual hI hs j hcard hcoverB W hW hWX hP

theorem physical_count_cap (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d)):
    (F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)≤8:=
  (Finset.card_le_card (fr.literal_plane_subset hs j)).trans (fr.Wplane_card hI j)

theorem physical_bad8_card (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (hbad:physicalP8Bad (F.literal hs) (3-k-d) d j=true):
    (F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)≠8:=by
  intro h8
  have hlo:=Finset.card_le_card (fr.literal_plane_subset hs j)
  change (F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)≤(fr.Wplane j).card at hlo
  have hhi:=fr.Wplane_card hI j
  have he:(fr.Wplane j).card=8:=by omega
  have hf:=fr.eight_p8bad_false hI hs j he
  simp [hbad] at hf

theorem physical_bad8_seven (hI:Fintype.card I≤21) (hs:∀a<3,s.size a≤5) (j:Fin (s.size d))
    (hcoverA:∀G:Finset I,CAtom fr.T.rotate G→∃i,i<s.size (3-k-d)∧F.supports (3-k-d) i=G)
    (hcoverB:∀G:Finset I,CAtom fr.T.rotate.rotate G→∃i,i<s.size k∧F.supports k i=G)
    (hbad:physicalP8Bad (F.literal hs) (3-k-d) d j=true):physicalSeven (F.literal hs) (3-k-d) d j=false:=by
  by_contra hn
  have h7:physicalSeven (F.literal hs) (3-k-d) d j=true:=by simpa using hn
  have hno:=fr.seven_no_exact_all hI hs j hcoverA hcoverB h7
  have hP:(F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)=7:=by
    unfold physicalSeven at h7;dsimp only at h7
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h7).1
  have hlo:=Finset.card_le_card (fr.literal_plane_subset hs j)
  change (F.literal hs).actualCount (planePred s F.graph (3-k-d) d j)≤(fr.Wplane j).card at hlo
  have hhi:=fr.Wplane_card hI j
  have h8:(fr.Wplane j).card=8:=by omega
  have hf:=fr.eight_p8bad_false hI hs j h8
  simp [hbad] at hf
end AnnPhysicalFrame

namespace PhysicalNumbering
variable {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I}

theorem axisFrame_coverB (N:PhysicalNumbering (K:=K) (I:=I) T s) (h:T.IsMinimal) (k d:Nat)
    (hk:k<3) (hd:d<3) (hkd:k≠d):
    ∀G:Finset I,CAtom (N.axisFrame h k d hk hd hkd).T.rotate.rotate G→∃i,i<s.size k∧N.family.supports k i=G:=
  (N.axisFrameWithCover h k d hk hd hkd).property.2.1

/-- All common geometric plane predicates are necessary for the literal
minimal length-21 tape, in every valid physical station numbering. -/
noncomputable def planeWitness (N:PhysicalNumbering (K:=K) (I:=I) T s) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,s.size a≤5):PlaneWitness (N.family.literal hs):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a c ha hc hac j hj
    let k:=3-a-c
    have hk:k<3:=by dsimp [k];omega
    have hkc:k≠c:=by dsimp [k];omega
    have he:3-k-c=a:=by dsimp [k];omega
    have hcap:=(N.axisFrame h k c hk hc hkc).physical_count_cap hI hs ⟨j,hj⟩
    rwa [he] at hcap
  · intro a c ha hc hac j hj hbad
    let k:=3-a-c
    have hk:k<3:=by dsimp [k];omega
    have hkc:k≠c:=by dsimp [k];omega
    have he:3-k-c=a:=by dsimp [k];omega
    have hbad':physicalP8Bad (N.family.literal hs) (3-k-c) c j=true:=by rwa [he]
    have hp:=(N.axisFrame h k c hk hc hkc).physical_bad8_card hI hs ⟨j,hj⟩ hbad'
    rwa [he] at hp
  · intro a c ha hc hac j hj hbad
    let k:=3-a-c
    have hk:k<3:=by dsimp [k];omega
    have hkc:k≠c:=by dsimp [k];omega
    have he:3-k-c=a:=by dsimp [k];omega
    have hbad':physicalP8Bad (N.family.literal hs) (3-k-c) c j=true:=by rwa [he]
    have hp:=(N.axisFrame h k c hk hc hkc).physical_bad8_seven hI hs ⟨j,hj⟩
      (N.axisFrame_coverA h k c hk hc hkc) (N.axisFrame_coverB h k c hk hc hkc) hbad'
    rwa [he] at hp
  · intro a c ha hc hac j hj hbad
    let k:=3-a-c
    have hk:k<3:=by dsimp [k];omega
    have hkc:k≠c:=by dsimp [k];omega
    have he:3-k-c=a:=by dsimp [k];omega
    by_contra hn
    have htwo:physicalTwoMiss (N.family.literal hs) a c j=true:=by simpa using hn
    have hbad':physicalP8Bad (N.family.literal hs) (3-k-c) c j=true:=by rwa [he]
    have htwo':physicalTwoMiss (N.family.literal hs) (3-k-c) c j=true:=by rwa [he]
    exact (N.axisFrame h k c hk hc hkc).strict_twoMiss_actual hI hs ⟨j,hj⟩
      (N.axisFrame_coverA h k c hk hc hkc) hbad' htwo'
  · intro a c ha hc hac ha2 i hi j hj hij h7 hn1 h7' hn1'
    let k:=3-a-c
    have hk:k<3:=by dsimp [k];omega
    have hkc:k≠c:=by dsimp [k];omega
    have he:3-k-c=a:=by dsimp [k];omega
    let fr:=N.axisFrame h k c hk hc hkc
    let i':Fin (s.size c):=⟨i,hi⟩
    let j':Fin (s.size c):=⟨j,hj⟩
    have hA:=N.axisFrame_coverA h k c hk hc hkc
    have hB:=N.axisFrame_coverB h k c hk hc hkc
    have ha2':s.size (3-k-c)=2:=by rwa [he]
    have hi7:physicalSeven (N.family.literal hs) (3-k-c) c i=true:=by rwa [he]
    have hj7:physicalSeven (N.family.literal hs) (3-k-c) c j=true:=by rwa [he]
    have hni:(N.family.literal hs).actualCount (needPred (N.family.literal hs) (3-k-c) c i)=1:=by rwa [he]
    have hnoi:=fr.seven_no_exact_all hI hs i' hA hB hi7
    have hnoj:=fr.seven_no_exact_all hI hs j' hA hB hj7
    have hnj':(N.family.literal hs).actualCount (needPred (N.family.literal hs) (3-k-c) c j)=1:=by rwa [he]
    exact fr.double_eight_false hI hs ha2' hA i' j' (fun h=>hij (congrArg Fin.val h)) hi7 hj7 hni hnj' hnoi hnoj

theorem acceptKey_actual (N:PhysicalNumbering (K:=K) (I:=I) T s) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,s.size a≤5):acceptKey s (N.family.graph.key s)=true:=
  (N.planeWitness h hI hs).accept_true N.family.graph_bounded hs hI (N.axisWitness h hI hs)

theorem orbit_accept_actual (N:PhysicalNumbering (K:=K) (I:=I) T s) (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (hs:∀a<3,s.size a≤5) (g:Graph) (hg:g∈Graph.orbit s N.family.graph):acceptKey s (g.key s)=true:=by
  obtain ⟨N',he⟩:=N.orbit_has_numbering g hg
  rw [←he]
  exact N'.acceptKey_actual h hI hs

#print axioms acceptKey_actual
#print axioms orbit_accept_actual
end PhysicalNumbering
end M3Graph
