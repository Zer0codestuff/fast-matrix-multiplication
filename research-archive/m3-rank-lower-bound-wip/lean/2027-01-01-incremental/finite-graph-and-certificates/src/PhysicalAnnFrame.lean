import PhysicalSetFamily
import AxisTransfer
import PlaneSelectors
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

structure AnnPhysicalFrame (F:StationFamilies I s) (k d:Nat) where
  T:Tape
  minimal:T.IsMinimal
  hk:k<3
  hd:d<3
  hkd:k≠d
  atomK:∀i<s.size k,CAtom T.rotate.rotate (F.supports k i)
  atomD:∀i<s.size d,CAtom T (F.supports d i)
  atomA:∀i<s.size (3-k-d),CAtom T.rotate (F.supports (3-k-d) i)

namespace AnnPhysicalFrame
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
variable (fr:AnnPhysicalFrame (K:=K) F k d)

noncomputable def dcol (j:Fin (s.size d)):Fin 3→K:=Classical.choose (fr.atomD j j.isLt).2
noncomputable def drow (j:Fin (s.size d)):Fin 3→K:=Classical.choose (Classical.choose_spec (fr.atomD j j.isLt).2)

theorem d_facts (j:Fin (s.size d)) : fr.dcol j≠0 ∧ fr.drow j≠0 ∧
    activeSlice fr.T (Matrix.vecMulVec (fr.dcol j) (fr.drow j))=F.supports d j:=
  Classical.choose_spec (Classical.choose_spec (fr.atomD j j.isLt).2)

noncomputable def kcol (i:Fin (s.size k)):Fin 3→K:=Classical.choose (fr.atomK i i.isLt).2
noncomputable def krow (i:Fin (s.size k)):Fin 3→K:=Classical.choose (Classical.choose_spec (fr.atomK i i.isLt).2)

theorem k_facts (i:Fin (s.size k)) : fr.kcol i≠0 ∧ fr.krow i≠0 ∧
    activeSlice fr.T.rotate.rotate (Matrix.vecMulVec (fr.kcol i) (fr.krow i))=F.supports k i:=
  Classical.choose_spec (Classical.choose_spec (fr.atomK i i.isLt).2)

theorem other_lt (fr:AnnPhysicalFrame (K:=K) F k d) : 3-k-d<3:=by have hk:=fr.hk;have hd:=fr.hd;have hkd:=fr.hkd;omega

theorem other_ne_d (fr:AnnPhysicalFrame (K:=K) F k d) : 3-k-d≠d:=by have hk:=fr.hk;have hd:=fr.hd;have hkd:=fr.hkd;omega

theorem station_inj (fr:AnnPhysicalFrame (K:=K) F k d) (a:Nat) (ha:a<3) (i j:Fin (s.size a)) (he:F.supports a i=F.supports a j):i=j:=by
  by_contra hn
  have hd:=F.disjoint a i j ha i.isLt j.isLt (fun h=>hn (Fin.ext h))
  rw [←he] at hd
  have hcard:=F.size3 a i ha i.isLt
  have h0:(F.supports a i)=∅:=(Finset.disjoint_self_iff_empty _).mp hd
  rw [h0] at hcard
  simp at hcard

theorem edgeHit (fr:AnnPhysicalFrame (K:=K) F k d) (a b i j:Nat) (ha:a<3) (hb:b<3) (hab:a≠b) (hi:i<s.size a) (hj:j<s.size b):
    keyEdges s F.graph a i b j=true↔(F.supports a i∩F.supports b j).Nonempty:=by
  unfold keyEdges
  rw [keyEdge_eq s F.graph F.graph_bounded a i b j ha hb hi hj,F.graph_edge a b i j ha hb hab hi hj]
  simp [supportHit]

theorem edgeMiss (fr:AnnPhysicalFrame (K:=K) F k d) (a b i j:Nat) (ha:a<3) (hb:b<3) (hab:a≠b) (hi:i<s.size a) (hj:j<s.size b):
    keyEdges s F.graph a i b j=false↔Disjoint (F.supports a i) (F.supports b j):=by
  unfold keyEdges
  rw [keyEdge_eq s F.graph F.graph_bounded a i b j ha hb hi hj,F.graph_edge a b i j ha hb hab hi hj]
  simp only [supportHit,decide_eq_false_iff_not]
  rw [intersect_nonempty_iff_not_disjoint]
  exact not_not

/-- The inferred annihilator predicate is sound even on labels not in any
atom: in that case both implications are simply absent. -/
theorem ann_zero (hs:∀a<3,s.size a≤5) (x:I) (j:Fin (s.size d))
    (hann:annTest s F.graph (F.label x) k d j=true):wRow fr.T (fr.drow j) x=0:=by
  classical
  change ((if has s k (F.label x) then !(keyEdges s F.graph k (labAt (F.label x) k) d j) else false) ||
    (if has s (3-k-d) (F.label x) && labAt (F.label x) d != j.val then
      keyEdges s F.graph (3-k-d) (labAt (F.label x) (3-k-d)) d j else false))=true at hann
  simp only [Bool.or_eq_true] at hann
  rcases hann with hK|hA
  · by_cases hh:has s k (F.label x)=true
    · have hi:labAt (F.label x) k<s.size k:=of_decide_eq_true hh
      have hm:keyEdges s F.graph k (labAt (F.label x) k) d j=false:=by simpa [hh] using hK
      have hdis:Disjoint (F.supports k (labAt (F.label x) k)) (F.supports d j):=
        (fr.edgeMiss k d _ j fr.hk fr.hd fr.hkd hi j.isLt).mp hm
      rw [←(fr.d_facts j).2.2] at hdis
      have hhmem:(x∈F.supports k (labAt (F.label x) k)):=(F.label_mem hs k _ x fr.hk hi).mp rfl
      exact missed_atom_W_plane fr.minimal.1 (by simp) _ _ (fr.d_facts j).1 (fr.atomK _ hi) hdis x hhmem
    · simp [hh] at hK
  · by_cases hh:has s (3-k-d) (F.label x) && labAt (F.label x) d != j.val
    · have hh':has s (3-k-d) (F.label x)=true ∧ labAt (F.label x) d≠j.val:=by simpa using hh
      have hi:labAt (F.label x) (3-k-d)<s.size (3-k-d):=of_decide_eq_true hh'.1
      have hm:keyEdges s F.graph (3-k-d) (labAt (F.label x) (3-k-d)) d j=true:=by simpa [hh] using hA
      have hhit:(F.supports (3-k-d) (labAt (F.label x) (3-k-d))∩F.supports d j).Nonempty:=
        (fr.edgeHit (3-k-d) d _ j fr.other_lt fr.hd fr.other_ne_d hi j.isLt).mp hm
      obtain ⟨h3,q,p,hq,hp,he⟩:=fr.atomA _ hi
      have hiA:x∈F.supports (3-k-d) (labAt (F.label x) (3-k-d)):=(F.label_mem hs (3-k-d) _ x fr.other_lt hi).mp rfl
      have hnot:x∉F.supports d j:=fun h=>hh'.2 ((F.label_mem hs d j x fr.hd j.isLt).mpr h)
      rw [←he,←(fr.d_facts j).2.2] at hhit
      exact hit_atom_tail_plane fr.minimal.1 q p _ _ hq hp (by simp) (he.symm ▸ h3) hhit x
        (Finset.mem_sdiff.mpr ⟨he.symm ▸ hiA,(fr.d_facts j).2.2.symm ▸ hnot⟩)
    · simp [hh] at hA

/-- Literal membership of the tested station prohibits annihilation. -/
theorem d_no_ann (fr:AnnPhysicalFrame (K:=K) F k d) (hs:∀a<3,s.size a≤5) (x:I) (j:Fin (s.size d))
    (hx:x∈F.supports d j):annTest s F.graph (F.label x) k d j=false:=by
  classical
  by_contra hn
  have ht:annTest s F.graph (F.label x) k d j=true:=by simpa using hn
  have hz:=fr.ann_zero hs x j ht
  rw [←(fr.d_facts j).2.2] at hx
  have hgamma:fr.T.gamma (Matrix.vecMulVec (fr.dcol j) (fr.drow j)) x≠0:=(Finset.mem_filter.mp hx).2
  rw [gamma_outer_wRow,hz] at hgamma
  simp at hgamma

/-- At a k-atom label, inferred annihilation is only possible if that
whole k-atom misses the tested d-atom. -/
theorem wrow_zero_k_miss (fr:AnnPhysicalFrame (K:=K) F k d) (x:I) (i:Fin (s.size k)) (j:Fin (s.size d))
    (hx:x∈F.supports k i) (hz:wRow fr.T (fr.drow j) x=0):
    keyEdges s F.graph k i d j=false:=by
  have hK:=fr.k_facts i
  have hmem:x∈activeSlice fr.T.rotate.rotate (Matrix.vecMulVec (fr.kcol i) (fr.krow i)):=hK.2.2.symm ▸ hx
  have hb:=rankOne_support3_bank fr.minimal.1.rotate.rotate _ _ hK.1 hK.2.1 (by simp) (hK.2.2.symm ▸ (fr.atomK _ i.isLt).1)
  have hcol:fr.T.W x∈pointBank (fr.kcol i):=hb ▸ activeU_mem fr.T.rotate.rotate _ x hmem
  have hnon:fr.T.W x≠0:=minimal_U_nonzero (minimal_rotate (minimal_rotate fr.minimal)) x
  have hOrth:dotProduct (fr.drow j) (fr.kcol i)=0:=by
    by_contra hh
    apply hnon
    ext u v
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp (hcol v)
    have he:dotProduct (fr.drow j) (fun u=>fr.T.W x u v)=0:=congrFun hz v
    rw [←ht,dotProduct_smul] at he
    have ht0:t=0:=(mul_eq_zero.mp he).resolve_right hh
    simpa [ht0] using (congrFun ht u).symm
  apply (fr.edgeMiss k d i j fr.hk fr.hd fr.hkd i.isLt j.isLt).mpr
  rw [←hK.2.2,←(fr.d_facts j).2.2]
  have hh:=(opposite_pairing_zero_iff_disjoint (T:=fr.T.rotate.rotate) fr.minimal.1.rotate.rotate
    (fr.dcol j) (fr.drow j) (fr.kcol i) (fr.krow i) (fr.d_facts j).1 hK.1 hK.2.1 (by simp)
    (hK.2.2.symm ▸ (fr.atomK _ i.isLt).1)).mp hOrth
  simpa only [rotate_three] using hh.symm

theorem k_ann_miss (fr:AnnPhysicalFrame (K:=K) F k d) (hs:∀a<3,s.size a≤5) (x:I) (i:Fin (s.size k)) (j:Fin (s.size d))
    (hx:x∈F.supports k i) (ha:annTest s F.graph (F.label x) k d j=true):
    keyEdges s F.graph k i d j=false:=
  fr.wrow_zero_k_miss x i j hx (fr.ann_zero hs x j ha)

end AnnPhysicalFrame
end M3Graph
