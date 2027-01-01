import TwoTriangleTermScale

/-! Exact support preservation under an arbitrary literal reindex and
nonzero per-label scaling. The same proof applies to each rotation;
all old atom covers are transported, not merely the six given tests. -/
namespace M3TwoTriangle
open M3Weighted233 M3Foundation M3Graph M3Atoms M3Native
open scoped Matrix BigOperators
variable {K I J:Type*} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "TTape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem scaleTape_gamma (T:TTape) (u v w:I→K) (C:Mat3 K) (i:I):
    (scaleTape T u v w).gamma C i=w i*T.gamma C i:=by
  simp only [MatrixTape.gamma,scaleTape,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro p hp
  apply Finset.sum_congr rfl;intro q hq
  ring

theorem activeSlice_scale (T:TTape) (u v w:I→K) (hw:∀i,w i≠0) (C:Mat3 K):
    activeSlice (scaleTape T u v w) C=activeSlice T C:=by
  classical
  ext i
  simp [activeSlice,scaleTape_gamma,hw]

theorem activeSlice_reindex_mem (T:TTape) (e:J≃I) (C:Mat3 K) (j:J):
    j∈activeSlice (T.reindex e) C↔e j∈activeSlice T C:=by
  classical
  simp only [activeSlice,Finset.mem_filter,Finset.mem_univ,true_and]
  rfl

theorem activeSlice_reindex_map (T:TTape) (e:J≃I) (C:Mat3 K):
    (activeSlice (T.reindex e) C).map e.toEmbedding=activeSlice T C:=by
  classical
  ext i
  obtain ⟨j,rfl⟩:=e.surjective i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k,hk,hkj⟩
    have he:k=j:=e.injective hkj
    subst k
    exact (activeSlice_reindex_mem T e C j).mp hk
  · intro hj;exact ⟨j,(activeSlice_reindex_mem T e C j).mpr hj,rfl⟩

theorem scaled_reindex_atom_old (T:TTape) (e:J≃I) (u v w:J→K) (hw:∀i,w i≠0)
    (G:Finset J) (h:CAtom (scaleTape (T.reindex e) u v w) G):
    CAtom T (G.map e.toEmbedding):=by
  obtain ⟨h3,a,r,ha,hr,hG⟩:=h
  refine ⟨by simpa using h3,a,r,ha,hr,?_⟩
  rw [activeSlice_scale _ u v w hw] at hG
  rw [←hG,activeSlice_reindex_map]

theorem scale_reindex_support_transfer (T:TTape) (e:J≃I) (u v w:J→K) (hw:∀i,w i≠0)
    (C:Mat3 K) (G:Finset I) (hG:activeSlice T C=G) (H:Finset J)
    (hH:∀j,e j∈G↔j∈H):
    activeSlice (scaleTape (T.reindex e) u v w) C=H:=by
  rw [activeSlice_scale _ u v w hw]
  ext j
  rw [activeSlice_reindex_mem,hG,hH]

end M3TwoTriangle
