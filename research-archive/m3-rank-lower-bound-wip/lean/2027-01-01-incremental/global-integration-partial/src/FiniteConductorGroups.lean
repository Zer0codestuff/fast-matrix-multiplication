import AtomCountTransport
import LocalNative

/-! Local finite-dyad group atomization. All results are conditional on
explicit native selector words and physical group hypotheses. The
projective finite-Segre degree bound and its conversion to these
hypotheses are separate obligations. -/
open scoped BigOperators Matrix
namespace M3Integration
open M3Foundation M3Native M3Conductor M3Atoms M3SharpPlane Module
variable {K P Q S I:Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [DecidableEq I]

def nativeCB (T:MatrixTape K P Q S I) (C:Matrix P S K) (c:I→K) : Prop :=
  ∀ B:Matrix S Q K, (∑ i,(T.beta B i*c i) • T.U i)=C*B

theorem nativeCB_gamma (T:MatrixTape K P Q S I) (hT:T.BrentExact) (C:Matrix P S K) :
    nativeCB T C (T.gamma C) := hT.mul_cycleCB C

theorem nativeCB_unique {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c) : c=T.gamma C := by
  classical
  let d:I→K:=fun i=>c i-T.gamma C i
  have hd : ∀ p q q' s,∑ i,d i*(T.U i p q*T.V i q' s)=0 := by
    intro p q q' s
    let B:Matrix S Q K:=Matrix.single s q' 1
    have h1:=congrFun (congrFun (hc B) p) q
    have h2:=congrFun (congrFun (hm.1.mul_cycleCB C B) p) q
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h1 h2
    have hβ (i:I):T.beta B i=T.V i q' s := alpha_coordinate_matrix T.rotate q' s i
    simp_rw [hβ] at h1 h2
    have he:=sub_eq_zero.mpr (h1.trans h2.symm)
    rw [←Finset.sum_sub_distrib] at he
    convert he using 1
    congr 1
    funext i
    simp [d]
    ring
  have hz := hm.held_pair_no_relation d hd
  funext i
  exact sub_eq_zero.mp (hz i)

def mapCols {R:Type*} [Fintype R] (L:(P→K)→ₗ[K] (P→K)) :
    Matrix P R K→ₗ[K] Matrix P R K where
  toFun M p r:=L (fun j=>M j r) p
  map_add':=by intro M N; ext p r; exact congrFun (L.map_add (fun j=>M j r) (fun j=>N j r)) p
  map_smul':=by intro a M; ext p r; exact congrFun (L.map_smul a (fun j=>M j r)) p

theorem mapCols_mul (L:(P→K)→ₗ[K] (P→K)) (C:Matrix P S K) (B:Matrix S Q K) :
    mapCols L (C*B)=(mapCols L C)*B := by
  ext p q
  have he : (fun j=>(C*B) j q)=∑ s,B s q • (fun j=>C j s) := by
    funext j
    simp [Matrix.mul_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  change L (fun j=>(C*B) j q) p=∑ s,L (fun j=>C j s) p*B s q
  rw [he,map_sum]
  simp_rw [map_smul]
  simp [Pi.smul_apply,smul_eq_mul,mul_comm]

theorem nativeCB_mapCols {T:MatrixTape K P Q S I} (C:Matrix P S K)
    (c:I→K) (hc:nativeCB T C c) (L:(P→K)→ₗ[K] (P→K)) :
    ∀ B:Matrix S Q K,(∑ i,(T.beta B i*c i) • mapCols L (T.U i))=(mapCols L C)*B := by
  intro B
  have hh:=congrArg (mapCols L) (hc B)
  rw [map_sum,mapCols_mul] at hh
  simpa only [map_smul] using hh

theorem nativeCB_mapCols_select {T:MatrixTape K P Q S I} (C:Matrix P S K)
    (c:I→K) (hc:nativeCB T C c) (L:(P→K)→ₗ[K] (P→K)) (G:Finset I)
    (hL:∀ i,c i≠0→mapCols L (T.U i)=if i∈G then T.U i else 0) :
    nativeCB T (mapCols L C) (fun i=>if i∈G then c i else 0) := by
  intro B
  rw [←nativeCB_mapCols C c hc L B]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hci:c i=0
  · simp [hci]
  · rw [hL i hci]
    by_cases hiG:i∈G <;> simp [hiG]

noncomputable def lineProjector (a:P→K) (g:Module.Dual K (P→K)) :
    (P→K)→ₗ[K] (P→K) :=
  (LinearMap.toSpanSingleton K _ a).comp ((g a)⁻¹ • g)

theorem lineProjector_apply (a:P→K) (g:Module.Dual K (P→K)) (v:P→K) :
    lineProjector a g v=((g a)⁻¹*g v) • a := rfl

theorem lineProjector_fixes (a:P→K) (g:Module.Dual K (P→K)) (hg:g a≠0) :
    lineProjector a g a=a := by
  rw [lineProjector_apply,inv_mul_cancel₀ hg,one_smul]

theorem lineProjector_kills (a b:P→K) (g:Module.Dual K (P→K)) (hg:g b=0) :
    lineProjector a g b=0 := by
  rw [lineProjector_apply,hg,mul_zero,zero_smul]

theorem mapCols_of_point_fix (a:P→K) (L:(P→K)→ₗ[K] (P→K)) (hL:L a=a)
    {R:Type*} [Fintype R] (U:Matrix P R K) (hU:U∈pointBank a) :
    mapCols L U=U := by
  ext p q
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU q)
  change L (fun j=>U j q) p=U p q
  rw [←hc,map_smul,hL]
  exact congrFun hc p

theorem mapCols_of_point_kill (a:P→K) (L:(P→K)→ₗ[K] (P→K)) (hL:L a=0)
    {R:Type*} [Fintype R] (U:Matrix P R K) (hU:U∈pointBank a) :
    mapCols L U=0 := by
  ext p q
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hU q)
  change L (fun j=>U j q) p=0
  rw [←hc,map_smul,hL,smul_zero]
  rfl

theorem mapCols_lineProjector (a:P→K) (g:Module.Dual K (P→K)) (C:Matrix P S K) :
    mapCols (lineProjector a g) C =
      Matrix.vecMulVec a (fun s=>(g a)⁻¹*g (fun p=>C p s)) := by
  ext p s
  change ((g a)⁻¹*g (fun p=>C p s))*a p=a p*((g a)⁻¹*g (fun p=>C p s))
  ring

/-- Isolating a low first-factor group by a physical projection yields
an actual atom when the selected group is active. -/
theorem selected_point_group_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c)
    (a:P→K) (ha:a≠0) (g:Module.Dual K (P→K))
    (G:Finset I) (hG:∀ i∈G,T.U i∈pointBank a)
    (hact:∃ i∈G,c i≠0)
    (hsel:∀ i,c i≠0→mapCols (lineProjector a g) (T.U i)=if i∈G then T.U i else 0) :
    ∃ A:Finset I,CAtom T A := by
  classical
  let r:S→K:=fun s=>(g a)⁻¹*g (fun p=>C p s)
  let C':=Matrix.vecMulVec a r
  have hrepr:=nativeCB_mapCols_select C c hc (lineProjector a g) G hsel
  rw [mapCols_lineProjector] at hrepr
  have hword:=nativeCB_unique hm C' _ hrepr
  have hr:r≠0 := by
    intro he
    obtain ⟨i,hi,hci⟩:=hact
    have hh:=congrFun hword i
    have hz:C'=0 := by simp [C',he]
    rw [if_pos hi,hz] at hh
    exact hci (by simpa [MatrixTape.gamma] using hh)
  let A:=activeSlice T C'
  have hsub:A⊆G := by
    intro i hi
    by_contra hnot
    have hh:=congrFun hword i
    rw [if_neg hnot] at hh
    exact (Finset.mem_filter.mp hi).2 hh.symm
  have hlow:=hpoint a ha A (fun i hi=>hG i (hsub hi))
  have hhigh:=rankOne_support_mass hm.1 a r ha hr
  rw [hq] at hhigh
  change 3≤A.card at hhigh
  exact ⟨A,by omega,a,r,ha,hr,rfl⟩

/-- One supported low group already supplies an actual support-three
atom. -/
theorem single_low_group_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c)
    (a:P→K) (ha:a≠0) (G:Finset I) (hG:∀ i∈G,T.U i∈pointBank a)
    (hsupp:∀ i,c i≠0→i∈G) (hact:∃ i,c i≠0) :
    ∃ A:Finset I,CAtom T A := by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord ha
  let g:Module.Dual K (P→K):=LinearMap.proj p
  have hg:g a≠0:=hp
  apply selected_point_group_atom hm hq hpoint C c hc a ha g G hG
  · obtain ⟨i,hi⟩:=hact
    exact ⟨i,hsupp i hi,hi⟩
  · intro i hi
    rw [if_pos (hsupp i hi)]
    exact mapCols_of_point_fix a _ (lineProjector_fixes a g hg) _ (hG i (hsupp i hi))

/-- Two supported low groups with different literal physical column
lines give an atom, even if their code words are coupled. -/
theorem two_low_groups_atom
    {T:MatrixTape K P Q S I} (hm:T.IsMinimal)
    (hq:Fintype.card Q=3) (hpoint:PointCapacity T)
    (C:Matrix P S K) (c:I→K) (hc:nativeCB T C c)
    (a b:P→K) (ha:a≠0) (hb:b≠0) (hab:a∉K∙b)
    (A B:Finset I) (hA:∀ i∈A,T.U i∈pointBank a) (hB:∀ i∈B,T.U i∈pointBank b)
    (hsupp:∀ i,c i≠0→i∈A ∨ i∈B) (hact:∃ i∈A,c i≠0) :
    ∃ G:Finset I,CAtom T G := by
  classical
  obtain ⟨g,hga,hgB⟩:=Submodule.exists_le_ker_of_notMem hab
  have hgb:g b=0 := LinearMap.mem_ker.mp (hgB (Submodule.mem_span_singleton_self b))
  apply selected_point_group_atom hm hq hpoint C c hc a ha g A hA hact
  intro i hi
  by_cases hiA:i∈A
  · rw [if_pos hiA]
    exact mapCols_of_point_fix a _ (lineProjector_fixes a g hga) _ (hA i hiA)
  · rw [if_neg hiA]
    have hiB: i∈B:=(hsupp i hi).resolve_left hiA
    exact mapCols_of_point_kill b _ (lineProjector_kills a b g hgb) _ (hB i hiB)

#print axioms nativeCB_unique
#print axioms mapCols_mul
#print axioms nativeCB_mapCols_select
#print axioms selected_point_group_atom
#print axioms single_low_group_atom
#print axioms two_low_groups_atom
end M3Integration
