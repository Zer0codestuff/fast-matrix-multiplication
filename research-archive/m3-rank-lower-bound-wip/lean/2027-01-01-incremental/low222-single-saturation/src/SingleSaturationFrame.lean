import SingleSaturationReindex
import CHigh222Proof05

/-! One saturated C-plane with two hit A stations and two missed B
stations. The verified companion splitter supplies a disjoint plane,
then the two-full-exterior extraction excludes the actual cover. -/
open scoped Matrix BigOperators
namespace M3Single222
open M3Graph M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane M3PlaneFilter M3Integration M3High222 M3Weighted233
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {F:StationFamilies I ns222} {k d:Nat}

set_option maxHeartbeats 1000000 in
theorem single_frame_impossible (C:HighFrame (K:=K) F k d) (hI:Fintype.card I=21)
    (haSize:ns222.size (3-k-d)=2) (hbSize:ns222.size k=2)
    (j:Fin (ns222.size d)) (h8:(C.fr.Wplane j).card=8)
    (hHit:∀i:Fin (ns222.size (3-k-d)),keyEdges ns222 F.graph (3-k-d) i d j=true)
    (hMiss:∀i:Fin (ns222.size k),keyEdges ns222 F.graph k i d j=false):False:=by
  classical
  let fr:=C.fr
  let T:=fr.T
  let I₀:=fr.Wplane j
  let L:=F.supports d j
  let a:=fr.dcol j
  let s:=fr.drow j
  have hD:=fr.d_facts j
  have hL:L.card=3:=F.size3 d j fr.hd j.isLt
  have h3:(activeSlice T (Matrix.vecMulVec a s)).card=3:=hD.2.2.symm ▸ hL
  let D:=highSplit C hI j h8
  let H:=D.group 0∪L
  let w:=D.normal 1
  have hg (i:I) (hi:i∈D.group 0):i∉I₀∧i∉L:=by
    have he: i∈D.group 0∪D.group 1:=Finset.mem_union.mpr (Or.inl hi)
    have he':= (D.exterior i).mp he
    rw [hD.2.2] at he'
    exact he'
  have hdisL:Disjoint L I₀:=by
    apply Finset.disjoint_left.mpr
    intro i hi hI'
    have hγ:fr.T.gamma (Matrix.vecMulVec a s) i≠0:=by
      have he:i∈activeSlice fr.T (Matrix.vecMulVec a s):=hD.2.2.symm ▸ hi
      simpa only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and] using he
    exact hγ (by rw [gamma_outer_wRow,(fr.Wplane_mem i j).mp hI',zero_dotProduct])
  have hdis:Disjoint H I₀:=by
    apply Finset.disjoint_left.mpr
    intro i hi hI'
    rcases Finset.mem_union.mp hi with hi|hi
    · exact (hg i hi).1 hI'
    · exact Finset.disjoint_left.mp hdisL hi hI'
  have hHL:H.card=8:=by
    change (D.group 0∪L).card=8
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun i hi hj=>(hg i hi).2 hj)),D.groupCard,hL]
  have hplane:∀i∈H,wRow T.rotate w i=0:=by
    intro i hi
    apply (wRow_eq_zero_iff T.rotate w i).mpr
    change T.U i∈columnBank (dotLin w).ker
    rcases Finset.mem_union.mp hi with hi|hi
    · exact D.companion 0 1 (by decide) i hi
    · have hbank:=rankOne_support3_bank fr.minimal.1 a s hD.1 hD.2.1 (by simp) h3
      have hU:T.U i∈pointBank a:=by
        rw [←hbank]
        exact activeU_mem T _ i (hD.2.2.symm ▸ hi)
      intro col
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU col)
      rw [←hc]
      exact Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr (D.normalStationZero 1))
  let ia:Fin 2→Fin (ns222.size (3-k-d)):=fun i=>⟨i.val,by rw [haSize];exact i.isLt⟩
  let ib:Fin 2→Fin (ns222.size k):=fun i=>⟨i.val,by rw [hbSize];exact i.isLt⟩
  let q:Fin 2→Fin 3→K:=fun i=>Classical.choose (fr.atomA (ia i) (ia i).isLt).2
  let p:Fin 2→Fin 3→K:=fun i=>Classical.choose (Classical.choose_spec (fr.atomA (ia i) (ia i).isLt).2)
  let t:Fin 2→Fin 3→K:=fun i=>fr.kcol (ib i)
  let b:Fin 2→Fin 3→K:=fun i=>fr.krow (ib i)
  have hA (i:Fin 2):q i≠0∧p i≠0∧activeSlice T.rotate (Matrix.vecMulVec (q i) (p i))=F.supports (3-k-d) (ia i):=
    Classical.choose_spec (Classical.choose_spec (fr.atomA (ia i) (ia i).isLt).2)
  have hB (i:Fin 2):t i≠0∧b i≠0∧activeSlice T.rotate.rotate (Matrix.vecMulVec (t i) (b i))=F.supports k (ib i):=fr.k_facts (ib i)
  have hA3 (i:Fin 2):(activeSlice T.rotate (Matrix.vecMulVec (q i) (p i))).card=3:=by
    rw [(hA i).2.2];exact F.size3 _ _ fr.other_lt (ia i).isLt
  have hB3 (i:Fin 2):(activeSlice T.rotate.rotate (Matrix.vecMulVec (t i) (b i))).card=3:=by
    rw [(hB i).2.2];exact F.size3 _ _ fr.hk (ib i).isLt
  have hBli:LinearIndependent K b:=two_atom_rows_independent (minimal_rotate (minimal_rotate fr.minimal)) (by simp)
    (strong_pointCapacity fr.minimal.1.rotate.rotate.reverse.rotate (by simp) (by simp) (by simp) hI.le)
    (fun i=>F.supports k (ib i))
    (fun i i' hh=>by
      apply Fin.ext
      exact congrArg (fun u:Fin (ns222.size k)=>u.val) (fr.station_inj k fr.hk _ _ hh))
    t b (fun i=>(hB i).1) (fun i=>(hB i).2.1)
    (fun i=>F.size3 _ _ fr.hk (ib i).isLt) (fun i=>(hB i).2.2)
  have hBdistinct:b 0∉K∙b 1:=by
    intro hh
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hh
    have he:∑ i:Fin 2,(![1,-c]:Fin 2→K) i•b i=0:=by
      rw [Fin.sum_univ_two];change (1:K)•b 0+(-c)•b 1=0
      rw [one_smul,neg_smul,hc,add_neg_cancel]
    have h0:(![1,-c]:Fin 2→K) 0=0:=(Fintype.linearIndependent_iff.mp hBli) _ he 0
    exact one_ne_zero h0
  have hBinside (i:Fin 2):activeSlice T.rotate.rotate (Matrix.vecMulVec (t i) (b i))⊆I₀:=by
    rw [(hB i).2.2]
    have hd:Disjoint (F.supports k (ib i)) (F.supports d j):=
      (fr.edgeMiss k d (ib i) j fr.hk fr.hd fr.hkd (ib i).isLt j.isLt).mp (hMiss (ib i))
    rw [←hD.2.2] at hd
    intro x hx
    exact (fr.Wplane_mem x j).mpr (missed_atom_W_plane fr.minimal.1 (by simp) a s hD.1 (fr.atomK _ (ib i).isLt) hd x hx)
  have hAmeet (i:Fin 2):(activeSlice T.rotate (Matrix.vecMulVec (q i) (p i))∩I₀).Nonempty:=by
    have hh:=(fr.edgeHit (3-k-d) d (ia i) j fr.other_lt fr.hd fr.other_ne_d (ia i).isLt j.isLt).mp (hHit (ia i))
    have ht:∃x,x∈F.supports (3-k-d) (ia i)∧x∉L:=by
      by_contra! hno
      have hsub:F.supports (3-k-d) (ia i)⊆L:=fun x hx=>hno x hx
      have hc:=F.oppositeOne (3-k-d) d (ia i) j fr.other_lt fr.hd fr.other_ne_d (ia i).isLt j.isLt
      change (F.supports (3-k-d) (ia i)∩L).card≤1 at hc
      rw [Finset.inter_eq_left.mpr hsub,F.size3 _ _ fr.other_lt (ia i).isLt] at hc
      omega
    obtain ⟨x,hx,hx'⟩:=ht
    rw [(hA i).2.2]
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,fr.A_tail_in_Wplane hI.le j (ia i) (ia i) hh h8 x hx hx'⟩⟩
  have hAcover (G:Finset I) (hG:CAtom T.rotate G):
      G=activeSlice T.rotate (Matrix.vecMulVec (q 0) (p 0))∨G=activeSlice T.rotate (Matrix.vecMulVec (q 1) (p 1)):=by
    obtain ⟨i,hi,he⟩:=C.coverA G hG
    have hi':i<2:=haSize ▸ hi
    have hcase:i=0∨i=1:=by omega
    rcases hcase with rfl|rfl
    · left;rw [(hA 0).2.2];exact he.symm
    · right;rw [(hA 1).2.2];exact he.symm
  apply companion_station_generic fr.minimal.1 hI I₀ H w (D.normalNonzero 1) hHL hdis hplane q p t b
    (fun i=>(hA i).1) (fun i=>(hA i).2.1) (fun i=>(hB i).1) (fun i=>(hB i).2.1) hA3 hB3 ?_ hBdistinct hBinside hAmeet hAcover
  rw [(hA 0).2.2,(hA 1).2.2]
  exact F.disjoint _ _ _ fr.other_lt (ia 0).isLt (ia 1).isLt (by change (0:Nat)≠1;decide)

#print axioms single_frame_impossible
end M3Single222
