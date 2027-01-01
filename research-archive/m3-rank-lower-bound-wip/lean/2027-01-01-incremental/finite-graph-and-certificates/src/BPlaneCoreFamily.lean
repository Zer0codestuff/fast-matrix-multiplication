import PhysicalAnnFrame
import AtomPairAxes
import TwoMissWitnesses
import ExactPlaneSeven
import ConductorGeometry
import ExactPlaneEight
import PhysicalCompanionContains

/- SOURCE PhysicalPairAxes.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
variable {s:Counts} {F:StationFamilies I s} {k d:Nat}
namespace AnnPhysicalFrame
variable (fr:AnnPhysicalFrame (K:=K) F k d)

theorem k_miss_dot (i:Fin (s.size k)) (j:Fin (s.size d)):
    keyEdges s F.graph k i d j=false ↔ dotProduct (fr.drow j) (fr.kcol i)=0:=by
  have hK:=fr.k_facts i;have hD:=fr.d_facts j
  rw [fr.edgeMiss k d i j fr.hk fr.hd fr.hkd i.isLt j.isLt,←hK.2.2,←hD.2.2,disjoint_comm]
  have he:=opposite_pairing_zero_iff_disjoint (T:=fr.T.rotate.rotate) fr.minimal.1.rotate.rotate
    (fr.dcol j) (fr.drow j) (fr.kcol i) (fr.krow i) hD.1 hK.1 hK.2.1 (by simp) (hK.2.2.symm ▸ (fr.atomK i i.isLt).1)
  simpa only [rotate_three] using he.symm

theorem k_hit_dot (i:Fin (s.size k)) (j:Fin (s.size d)) (h:keyEdges s F.graph k i d j=true):
    dotProduct (fr.drow j) (fr.kcol i)≠0:=by
  intro hz
  have hh:=(fr.k_miss_dot i j).mpr hz
  simp [h] at hh

theorem k_pair_independent (hI:Fintype.card I≤21) (i i':Fin (s.size k)) (hn:i≠i'):
    LinearIndependent K (![fr.kcol i,fr.kcol i']:Fin 2→Fin 3→K):=by
  let e:Fin 2→Fin (s.size k):=![i,i']
  have he:Function.Injective e:=by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [e,eq_comm]
  have hh:=two_atom_columns_independent (minimal_rotate (minimal_rotate fr.minimal)) (by simp)
    (strong_pointCapacity fr.minimal.1.rotate.rotate (by simp) (by simp) (by simp) hI)
    (fun u=>F.supports k (e u)) (fun _ _ h=>he (fr.station_inj k fr.hk _ _ h))
    (fun u=>fr.kcol (e u)) (fun u=>fr.krow (e u))
    (fun u=>(fr.k_facts (e u)).1) (fun u=>(fr.k_facts (e u)).2.1)
    (fun u=>(fr.atomK _ (e u).isLt).1) (fun u=>(fr.k_facts (e u)).2.2)
  have he':(fun u=>fr.kcol (e u))=(![fr.kcol i,fr.kcol i']:Fin 2→Fin 3→K):=by funext u;fin_cases u <;> rfl
  rwa [he'] at hh

end AnnPhysicalFrame
end M3Graph

#print axioms M3Graph.AnnPhysicalFrame.k_miss_dot
#print axioms M3Graph.AnnPhysicalFrame.k_pair_independent

/- SOURCE TwoMissIncidenceB.lean -/

/-! Strict two-miss filter with only actual station tests, designated
incidence labels, their literal physical pairing guards, and the
plane-size≤7 hypothesis. The bad-column/bad-row tests are derived
internally by the reciprocal C frame. -/
open scoped BigOperators Matrix
namespace M3PlaneFilter
open M3Foundation M3Conductor M3Native M3Atoms M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I] [DecidableEq K]

theorem exact_strict_two_miss_incidence
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact)
    (hI:Fintype.card I≤21) (a r q p a' r':Fin 3→K)
    (ha:a≠0) (hr:r≠0) (hq:q≠0) (hp:p≠0) (ha':a'≠0) (hr':r'≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (hA3:(activeSlice T.rotate (Matrix.vecMulVec q p)).card=3)
    (hC'3:(activeSlice T (Matrix.vecMulVec a' r')).card=3)
    (j k z:I) (hjk:j≠k) (hjz:j≠z) (hkz:k≠z)
    (hj:j∈activeSlice T (Matrix.vecMulVec a r))
    (hk:k∈activeSlice T (Matrix.vecMulVec a r))
    (hz:z∈activeSlice T (Matrix.vecMulVec a r))
    (hzA:z∈activeSlice T.rotate (Matrix.vecMulVec q p))
    (t₁ t₂ b₁ b₂:Fin 3→K) (ht₁:t₁≠0) (ht₂:t₂≠0) (hb₁:b₁≠0) (hb₂:b₂≠0)
    (hli:LinearIndependent K (![t₁,t₂] : Fin 2→Fin 3→K))
    (hli':LinearIndependent K (![t₂,t₁] : Fin 2→Fin 3→K))
    (hr₁:dotProduct r t₁=0) (hr₂:dotProduct r t₂=0)
    (hr'₁:dotProduct r' t₁≠0) (hr'₂:dotProduct r' t₂≠0)
    (G H:Finset I) (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t₁ b₁)=G)
    (hH:activeSlice T.rotate.rotate (Matrix.vecMulVec t₂ b₂)=H)
    (hG3:G.card=3) (hH3:H.card=3) (hGH:Disjoint G H)
    (hX:Disjoint (G∪H) ({j,k}:Finset I))
    (gA gC hA hC:I) (hgAC:gA≠gC) (hhAC:hA≠hC)
    (hgAG:gA∈G) (hgCG:gC∈G) (hhAH:hA∈H) (hhCH:hC∈H)
    (hgA:gA∈activeSlice T.rotate (Matrix.vecMulVec q p))
    (hhA:hA∈activeSlice T.rotate (Matrix.vecMulVec q p))
    (hgC:gC∈activeSlice T (Matrix.vecMulVec a' r'))
    (hhC:hC∈activeSlice T (Matrix.vecMulVec a' r'))
    (hcap:(Finset.univ.filter fun i=>wRow T r i=0 : Finset I).card≤7)
    (huncovered:∀ i∈({j,k}:Finset I),∀ R:Finset I,CAtom T.rotate R→i∉R) : False := by
  classical
  obtain ⟨Qstar,hXV,hXrow,hA_bad⟩ := two_miss_C_frame_Qstar h hI a r q p ha hr hq hp hC3 hA3
    j k z hjz hkz hj hk hz hzA
  have hGbank := rankOne_support3_bank h.rotate.rotate t₁ b₁ ht₁ hb₁ (by simp) (hG ▸ hG3)
  have hHbank := rankOne_support3_bank h.rotate.rotate t₂ b₂ ht₂ hb₂ (by simp) (hH ▸ hH3)
  rw [hG] at hGbank
  rw [hH] at hHbank
  have hplane : ∀ i∈G∪H,wRow T r i=0 := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨v,hv⟩ := pointBank_outer_exists t₁ (T.W i) (hGbank ▸ activeU_mem T.rotate.rotate G i hi)
      rw [wRow_outer T r i t₁ v hv,hr₁,zero_smul]
    · obtain ⟨v,hv⟩ := pointBank_outer_exists t₂ (T.W i) (hHbank ▸ activeU_mem T.rotate.rotate H i hi)
      rw [wRow_outer T r i t₂ v hv,hr₂,zero_smul]
  have hmin := exact_minimal21 h.rotate hI
  have hgCbad : (T.V gC).mulVec t₂≠0 :=
    nonzero_rowpoint_mulVec (T.V gC) r' t₂
      (rankOne_support3_transpose_bank h a' r' ha' hr' (by simp) hC'3 gC hgC)
      (minimal_U_nonzero hmin gC) hr'₂
  have hhCbad : (T.V hC).mulVec t₁≠0 :=
    nonzero_rowpoint_mulVec (T.V hC) r' t₁
      (rankOne_support3_transpose_bank h a' r' ha' hr' (by simp) hC'3 hC hhC)
      (minimal_U_nonzero hmin hC) hr'₁
  let Gbad : Finset I := {gA,gC}
  let Hbad : Finset I := {hA,hC}
  have hGb:Gbad⊆G := by intro i hi; simp [Gbad] at hi; rcases hi with rfl|rfl; exact hgAG; exact hgCG
  have hHb:Hbad⊆H := by intro i hi; simp [Hbad] at hi; rcases hi with rfl|rfl; exact hhAH; exact hhCH
  have hGb2:2≤Gbad.card := by simp [Gbad,hgAC]
  have hHb2:2≤Hbad.card := by simp [Hbad,hhAC]
  have hbG:∀ i∈Gbad,T.V i∉columnBank Qstar ∨ (T.V i).mulVec t₂≠0 := by
    intro i hi
    simp [Gbad] at hi
    rcases hi with rfl|rfl
    · exact Or.inl (hA_bad _ hgA)
    · exact Or.inr hgCbad
  have hbH:∀ i∈Hbad,T.V i∉columnBank Qstar ∨ (T.V i).mulVec t₁≠0 := by
    intro i hi
    simp [Hbad] at hi
    rcases hi with rfl|rfl
    · exact Or.inl (hA_bad _ hhA)
    · exact Or.inr hhCbad
  obtain ⟨A,hAtom,hi⟩ := exact_strict_two_miss_filter h hI a r ha hr hC3 t₁ t₂ b₁ b₂
    ht₁ ht₂ hb₁ hb₂ hli hli' hr₁ hr₂ G H Gbad Hbad j k hjk hj hk hG hH hG3 hH3 hGH
    hX hGb hHb hGb2 hHb2 hplane hcap Qstar hXV (hXrow t₁ hr₁) (hXrow t₂ hr₂) hbG hbH
  obtain ⟨i,hi⟩ := hi
  exact huncovered i (Finset.mem_inter.mp hi).2 _ hAtom (Finset.mem_inter.mp hi).1

#print axioms exact_strict_two_miss_incidence
end M3PlaneFilter

/- SOURCE PlaneSevenProjection.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- The selected rank-one test has precisely one exterior active literal.
Contracting against the actual C row identifies that literal V factor as
an outer product in the test's physical column. -/
theorem selector_literal_V {T:Tape} (h:T.BrentExact) (J:Finset I) (r q:Fin 3→K)
    (hr:r≠0) (x:I) (hx:x∉J) (hw:wRow T r x≠0)
    (hz:∀i∈J,wRow T r i=0)
    (hα:T.alpha (Matrix.vecMulVec q (wRow T r x)) x=1)
    (hother:∀i∉J,i≠x→T.alpha (Matrix.vecMulVec q (wRow T r x)) i=0):
    T.V x=Matrix.vecMulVec q r:=by
  classical
  obtain ⟨p,hp⟩:=M3Pointcap.exists_nonzero_coord hw
  let a:Fin 3→K:=Pi.single p 1
  have ha:dotProduct (wRow T r x) a≠0:=by simpa [a,dotProduct,Pi.single_apply,mul_ite] using hp
  have hnative:=plane_restricted_native_product h r ({x}:Finset I) (Matrix.vecMulVec q (wRow T r x))
    (fun i hi=>by by_cases hJ:i∈J;exact Or.inr (hz i hJ);exact Or.inl (hother i hJ (by simpa using hi))) a
  simp only [Finset.sum_singleton,hα,mul_one,Matrix.vecMulVec_mulVec] at hnative
  ext u v
  have he:=congrFun (congrFun hnative u) v
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply] at he
  apply mul_left_cancel₀ ha
  change dotProduct (wRow T r x) a * T.V x u v = (q u * dotProduct (wRow T r x) a) * r v at he
  rw [Matrix.vecMulVec_apply]
  linear_combination he

/-- Scalar projection of the native A-C multiplication along a functional
annihilating the selected A column. All terms outside the physical plane
vanish, including the selected exterior literal. -/
theorem selector_projection_zero {T:Tape} (h:T.BrentExact) (J:Finset I) (q p φ:Fin 3→K)
    (hφ:dotProduct φ q=0) (x:I) (hV:T.V x∈pointBank q)
    (hother:∀i∉J,i≠x→T.alpha (Matrix.vecMulVec q p) i=0)
    (a r:Fin 3→K) (s:Fin 3):
    ∑ i∈J,T.alpha (Matrix.vecMulVec q p) i * T.gamma (Matrix.vecMulVec a r) i *
      dotProduct φ (fun u=>T.V i u s)=0:=by
  classical
  let A:=Matrix.vecMulVec q p
  let C:=Matrix.vecMulVec a r
  let f:=fun i : I=>T.alpha A i * T.gamma C i * dotProduct φ (fun u=>T.V i u s)
  have he:∑ i,f i=0:=by
    have hh:=congrArg (fun M:Matrix (Fin 3) (Fin 3) K=>dotProduct φ (fun u=>M u s)) (h.mul_cycleAC A C)
    have hL:dotProduct φ (fun u=>(∑ i,(T.alpha A i*T.gamma C i) • T.V i) u s)=∑ i,f i:=by
      simp only [dotProduct,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      unfold f dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      ring
    have hR:dotProduct φ (fun u=>(A*C) u s)=0:=by
      rw [show A*C=dotProduct p a • Matrix.vecMulVec q r from by rw [show A=Matrix.vecMulVec q p from rfl,show C=Matrix.vecMulVec a r from rfl,Matrix.vecMulVec_mul_vecMulVec]; ext; simp [Matrix.vecMulVec_apply]; ring]
      simp only [dotProduct,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
      have hz:∑ u,φ u*q u=0:=hφ
      calc
        (∑ u,φ u*(dotProduct p a*(q u*r s)))=(∑ u,φ u*q u)*(dotProduct p a*r s):=by
          rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro u hu;ring
        _=0:=by rw [hz,zero_mul]
    simp only [mul_comm (T.gamma C _) (T.alpha A _)] at hh
    rw [hL,hR] at hh
    exact hh
  have hsub:∑ i∈J,f i=∑ i,f i:=by
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i hi hnot
    by_cases hie:i=x
    · subst i
      obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp (hV s)
      have hdot:dotProduct φ (fun u=>T.V x u s)=0:=by rw [←hz,dotProduct_smul,hφ,smul_zero]
      simp [f,hdot]
    · simp [f,A,hother i hnot hie]
  exact hsub.trans he

/-- Elementary row separator for a nonzero vector outside a fixed
one-dimensional subspace. -/
theorem separator_line (u v:Fin 3→K) (hu:u≠0) (hv:v∉K∙u):
    ∃ r:Fin 3→K,dotProduct r u=0∧dotProduct r v≠0:=by
  classical
  by_contra hn
  push_neg at hn
  have hh: v∈laneAnnihilator (laneAnnihilator (K∙u)):=by
    apply (Submodule.mem_dualAnnihilator (dotLin v)).mpr
    intro r hr
    have hru:dotProduct r u=0:=(Submodule.mem_dualAnnihilator (dotLin r)).mp hr u (Submodule.mem_span_singleton_self u)
    change dotProduct v r=0
    rw [dotProduct_comm]
    exact hn r hru
  rw [laneAnnihilator_twice] at hh
  exact hv hh

/-- At a literal label of a three-term station with fixed V column,
a projected V row is a nonzero scalar times its reciprocal row unless
the projector annihilates the whole fixed column. -/
theorem projected_outer_row (q v φ:Fin 3→K) (s:Fin 3):
    dotProduct φ (fun u=>Matrix.vecMulVec q v u s)=dotProduct φ q * v s:=by
  simp only [dotProduct,Matrix.vecMulVec_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  ring


/-- Dual separation of all matrix columns characterizes the physical
point bank. -/
theorem pointBank_of_projected_zero (q:Fin 3→K) (hq:q≠0) (V:Matrix (Fin 3) (Fin 3) K)
    (h:∀φ:Fin 3→K,dotProduct φ q=0→∀s:Fin 3,dotProduct φ (fun u=>V u s)=0):
    V∈pointBank q:=by
  intro s
  by_contra hn
  obtain ⟨φ,hφ,hv⟩:=separator_line q (fun u=>V u s) hq hn
  exact hv (h φ hφ s)

/-- Reciprocal frames give explicit coordinate tests without matrix
inversion; the normalizing native gamma coefficient is retained. -/
theorem reciprocal_test {G:Finset I} (b d:G→Fin 3→K) (g:G→K)
    (h:∀i j,g i*dotProduct (d i) (b j)=if i=j then 1 else 0) (x i:G):
    dotProduct (g x • d x) (b i)=if x=i then 1 else 0:=by
  rw [smul_dotProduct]
  exact h x i

end M3Graph

#print axioms M3Graph.selector_literal_V
#print axioms M3Graph.selector_projection_zero
#print axioms M3Graph.separator_line

/- SOURCE PhysicalPlaneLinAlg.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

theorem columnBank_range_le (U:Matrix (Fin 3) (Fin 3) K) (H:Submodule K (Fin 3→K))
    (hU:U∈columnBank H):U.mulVecLin.range≤H:=by
  rw [Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact hU j

theorem normal_ker_dim2 (w:Fin 3→K) (hw:w≠0):Module.finrank K (dotLin w).ker=2:=by
  have hn:dotLin w≠0:=by intro he;exact hw (dotLin_injective (by simpa using he))
  have hf:=nonzeroForm_ker_finrank (dotLin w) hn
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hf
  omega

end M3Graph

#print axioms M3Graph.columnBank_range_le
#print axioms M3Graph.normal_ker_dim2

/- SOURCE PhysicalDoubleCompanion.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter M3SharpPlane
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- Two distinct original saturated W-planes force every common exterior
nonold label to be a rank-one U factor. Companion membership in each of
the two transverse planes is exact, with no upper-rank assumption. -/
theorem two_saturated_companion_rank_one {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a c r s:Fin 3→K) (ha:a≠0) (hc:c≠0) (hr:r≠0) (hs:s≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (h3':(activeSlice T (Matrix.vecMulVec c s)).card=3)
    (hd:Disjoint (activeSlice T (Matrix.vecMulVec a r)) (activeSlice T (Matrix.vecMulVec c s)))
    (J J':Finset I) (h8:J.card=8) (h8':J'.card=8)
    (hJ:∀i∈J,wRow T r i=0) (hJ':∀i∈J',wRow T s i=0)
    (i:I) (hi:i∉J) (hi':i∉J') (hiC:i∉activeSlice T (Matrix.vecMulVec a r))
    (hiC':i∉activeSlice T (Matrix.vecMulVec c s)):
    Module.finrank K (T.U i).mulVecLin.range≤1:=by
  classical
  obtain ⟨F,w,hw,hF8,hFJ,hCsub,hiF,hFU⟩:=exact_companion_containing_label h hI a r ha hr h3 J h8 hJ i hi hiC
  obtain ⟨F',w',hw',hF8',hFJ',hCsub',hiF',hFU'⟩:=exact_companion_containing_label h hI c s hc hs h3' J' h8' hJ' i hi' hiC'
  let H:Submodule K (Fin 3→K):=(dotLin w).ker
  let H':Submodule K (Fin 3→K):=(dotLin w').ker
  have hH:Module.finrank K H=2:=normal_ker_dim2 w hw
  have hH':Module.finrank K H'=2:=normal_ker_dim2 w' hw'
  have hC1:activeSlice T (Matrix.vecMulVec a r)⊆J':=
    exact_saturated_plane8_no_cross h hI c a s r hc ha hs hr h3' h3 hd.symm J' h8' hJ'
  have hne:H≠H':=by
    intro he
    obtain ⟨l,hl⟩:=Finset.card_pos.mp (by rw [h3];omega)
    have hlF:l∈F:=hCsub hl
    have hlH:T.U l∈columnBank H':=by
      have hh:=hFU l hlF
      change T.U l∈columnBank H at hh
      rwa [he] at hh
    have hlF':l∈F':=saturated_plane_membership T (exact_plane_capacity8 h hI) H' hH' F' hF8' hFU' l hlH
    exact (Finset.disjoint_left.mp hFJ') hlF' (hC1 hl)
  have hdim:Module.finrank K (H⊓H' : Submodule K (Fin 3→K))≤1:=by
    by_contra hn
    have h1:Module.finrank K H≤Module.finrank K (H⊓H' : Submodule K (Fin 3→K)):=by omega
    have h2:Module.finrank K H'≤Module.finrank K (H⊓H' : Submodule K (Fin 3→K)):=by omega
    have he: H⊓H'=H:=Submodule.eq_of_le_of_finrank_le inf_le_left h1
    have he': H⊓H'=H':=Submodule.eq_of_le_of_finrank_le inf_le_right h2
    exact hne (he.symm.trans he')
  have hle:(T.U i).mulVecLin.range≤H⊓H':=
    le_inf (columnBank_range_le _ _ (hFU i hiF)) (columnBank_range_le _ _ (hFU' i hiF'))
  exact (Submodule.finrank_mono hle).trans hdim

end M3Graph

#print axioms M3Graph.two_saturated_companion_rank_one
