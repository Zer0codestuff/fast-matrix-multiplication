import RegularDyadPairProbes
/-! A dyad bank in a two-dimensional left plane with dimension at most
three admits a nonzero binary normal.  A regular normal identifies
left/right projective directions; a singular normal has two rulings.
This avoids any classification of algebraic curves. -/
open scoped Matrix BigOperators
namespace M3Atoms
open M3Foundation M3Native M3Conductor
variable {K P J:Type*} [Field K] [Fintype P] [Fintype J]

noncomputable def planeDyad (H:Submodule K (P→K)) (a:H) (b:Fin 2→K) : columnBank (Q:=Fin 2) H :=
  (columnBankEquiv H).symm (fun j=> b j•a)

theorem planeDyad_val (H:Submodule K (P→K)) (a:H) (b:Fin 2→K) :
    (planeDyad H a b).val=Matrix.vecMulVec a.val b:=by
  ext i j
  change b j*a.val i=a.val i*b j
  exact mul_comm _ _

noncomputable def planeDyadNormal (H:Submodule K (P→K))
    (φ:Module.Dual K (columnBank (Q:=Fin 2) H)) : H→ₗ[K](Fin 2→K) where
  toFun a:=fun j=>φ (planeDyad H a (Pi.single j 1))
  map_add' a a' :=by
    funext j
    have he:planeDyad H (a+a') (Pi.single j 1)=planeDyad H a (Pi.single j 1)+planeDyad H a' (Pi.single j 1):=by
      apply Subtype.ext
      simp [planeDyad_val,Matrix.add_vecMulVec]
    rw [he,map_add]
    rfl
  map_smul' t a:=by
    funext j
    have he:planeDyad H (t•a) (Pi.single j 1)=t•planeDyad H a (Pi.single j 1):=by
      apply Subtype.ext
      rw [planeDyad_val]
      change Matrix.vecMulVec (t•a.val) _=t•(planeDyad H a (Pi.single j 1)).val
      rw [planeDyad_val,Matrix.smul_vecMulVec]
    rw [he,map_smul]
    rfl

theorem planeDyadNormal_eval (H:Submodule K (P→K)) (φ:Module.Dual K (columnBank (Q:=Fin 2) H))
    (a:H) (b:Fin 2→K) : dotProduct (planeDyadNormal H φ a) b=φ (planeDyad H a b):=by
  have he:planeDyad H a b=∑ j:Fin 2,b j•planeDyad H a (Pi.single j 1):=by
    apply Subtype.ext
    ext p q
    fin_cases q <;> simp [planeDyad_val,Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.single_apply,smul_eq_mul,ite_mul,mul_comm]
  rw [he,map_sum]
  simp [dotProduct,planeDyadNormal,map_smul,smul_eq_mul,mul_comm]

theorem planeDyadNormal_nonzero (H:Submodule K (P→K)) (φ:Module.Dual K (columnBank (Q:=Fin 2) H))
    (hφ:φ≠0) : planeDyadNormal H φ≠0:=by
  intro hn
  apply hφ
  apply LinearMap.ext
  intro M
  rw [LinearMap.zero_apply]
  have he:M=∑ j:Fin 2,planeDyad H ((columnBankEquiv H) M j) (Pi.single j 1):=by
    apply Subtype.ext
    ext p q
    fin_cases q <;> simp [planeDyad_val,Matrix.vecMulVec_apply,Pi.single_apply,columnBankEquiv,mul_ite]
  rw [he,map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [←planeDyadNormal_eval H φ,hn,LinearMap.zero_apply,zero_dotProduct]

theorem dyad_plane_normal (H:Submodule K (P→K)) (hd:Module.finrank K H=2)
    (a:J→P→K) (b:J→Fin 2→K) (ha:∀ j,a j∈H)
    (hL:Module.finrank K (dyadTwoBank a b)≤3) :
    ∃ n:H→ₗ[K](Fin 2→K),n≠0∧∀ j,dotProduct (n ⟨a j,ha j⟩) (b j)=0:=by
  let C:=columnBank (Q:=Fin 2) H
  let L:=Submodule.span K (Set.range fun j=>planeDyad H ⟨a j,ha j⟩ (b j))
  have he:L.map C.subtype=dyadTwoBank a b:=by
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y,⟨j,rfl⟩,rfl⟩
      exact ⟨j,(planeDyad_val H ⟨a j,ha j⟩ (b j)).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,planeDyad_val _ _ _⟩
  have hdim:Module.finrank K L≤3:=by
    have hh:=(Submodule.equivMapOfInjective C.subtype C.subtype_injective L).finrank_eq
    rw [he] at hh
    rwa [hh]
  have hC:Module.finrank K C=4:=by rw [columnBank_finrank,hd,Fintype.card_fin]
  have hp:L<⊤:=by
    apply lt_top_iff_ne_top.mpr
    intro hz
    rw [hz,finrank_top,hC] at hdim
    omega
  obtain ⟨φ,hφ,hφL⟩:=Submodule.exists_dual_map_eq_bot_of_lt_top hp inferInstance
  refine ⟨planeDyadNormal H φ,planeDyadNormal_nonzero H φ hφ,?_⟩
  intro j
  rw [planeDyadNormal_eval]
  have hm:φ (planeDyad H ⟨a j,ha j⟩ (b j))∈L.map φ:=⟨_,Submodule.subset_span ⟨j,rfl⟩,rfl⟩
  rw [hφL,Submodule.mem_bot] at hm
  exact hm

-- A nonzero binary row has a one-dimensional kernel, all of whose
-- nonzero vectors represent the same projective direction.
theorem fin2_common_annihilator_line (r x y:Fin 2→K) (hr:r≠0) (hy:y≠0)
    (hx:dotProduct r x=0) (hry:dotProduct r y=0) : x∈K∙y:=by
  let H:=(dotLin r).ker
  have hyH:y∈H:=hry
  have hxH:x∈H:=hx
  have hrH:(∀ a∈(K∙r),∀ b∈H,dotProduct a b=0):=by
    intro a ha b hb
    obtain ⟨t,rfl⟩:=Submodule.mem_span_singleton.mp ha
    rw [smul_dotProduct,show dotProduct r b=0 from hb,smul_zero]
  have hd:=dot_orth_dim (K∙r) H hrH
  rw [finrank_span_singleton hr,Fintype.card_fin] at hd
  have he:K∙y=H:=Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hyH) (by rw [finrank_span_singleton hy];omega)
  exact he.symm ▸ hxH

theorem injective_normal_projectivity (H:Submodule K (P→K)) (n:H→ₗ[K](Fin 2→K))
    (hn:Function.Injective n) (a a':H) (b b':Fin 2→K)
    (ha:a≠0) (ha':a'≠0) (hb:b≠0) (hb':b'≠0)
    (h0:dotProduct (n a) b=0) (h1:dotProduct (n a') b'=0) :
    a.val∈K∙a'.val↔b∈K∙b':=by
  have hna:n a≠0:=by intro he;exact ha (hn (he.trans n.map_zero.symm))
  have hna':n a'≠0:=by intro he;exact ha' (hn (he.trans n.map_zero.symm))
  constructor
  · intro he
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp he
    have hs':s•a'=a:=Subtype.ext hs
    have hs0:s≠0:=by intro hz;rw [hz,zero_smul] at hs';exact ha hs'.symm
    have hh:n a=s•n a':=by rw [←map_smul,hs']
    rw [hh,smul_dotProduct,smul_eq_mul] at h0
    exact fin2_common_annihilator_line _ _ _ hna' hb' ((mul_eq_zero.mp h0).resolve_left hs0) h1
  · intro he
    obtain ⟨t,ht⟩:=Submodule.mem_span_singleton.mp he
    have ht0:t≠0:=by intro hz;rw [hz,zero_smul] at ht;exact hb ht.symm
    rw [←ht,dotProduct_smul,smul_eq_mul] at h0
    have hh:n a∈K∙n a':=fin2_common_annihilator_line b' _ _ hb' hna'
      (by rw [dotProduct_comm];exact (mul_eq_zero.mp h0).resolve_left ht0) (by rwa [dotProduct_comm])
    obtain ⟨s,hs⟩:=Submodule.mem_span_singleton.mp hh
    have heq:s•a'=a:=hn (by rw [map_smul,hs])
    exact Submodule.mem_span_singleton.mpr ⟨s,congrArg Subtype.val heq⟩

#print axioms dyad_plane_normal
#print axioms injective_normal_projectivity
end M3Atoms
