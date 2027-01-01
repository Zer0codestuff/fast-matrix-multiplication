import BlockCompressionRank
/-! A concise net of dimension at most two cannot support a nonminimal
second conductor. This version uses only common radicals, avoiding
classification of pure cubic tensors and valid in every characteristic. -/
namespace M3Foundation
variable {K V S F Y : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup S] [Module K S]
variable [AddCommGroup F] [Module K F] [AddCommGroup Y] [Module K Y]
variable [FiniteDimensional K V] [FiniteDimensional K S] [FiniteDimensional K F]

def ConciseNet (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y) : Prop :=
    ∀ x : V,(∀ s : S,eval x (Q s)=0)→x=0

def NetCompatible (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y) (T : V→ₗ[K] S) : Prop :=
    ∀ x y : V,eval x (Q (T y))=eval y (Q (T x))

theorem net_kernel_annihilates_range (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y)
    (T : V→ₗ[K] S) (hT : NetCompatible Q eval T) (x : V) (hx : x∈(Q.comp T).ker) :
    (Q.comp T).range ≤ (eval x).ker := by
  rintro q ⟨y,rfl⟩
  change eval x (Q (T y))=0
  change Q (T x)=0 at hx
  rw [hT,hx,map_zero]

theorem net_compatible_range_strict (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y)
    (hV : Module.finrank K V=3) (hq : Module.finrank K Q.range≤2)
    (hc : ConciseNet Q eval) (T : V→ₗ[K] S) (hT : NetCompatible Q eval T) :
    Module.finrank K (Q.comp T).range < Module.finrank K Q.range := by
  have hle : (Q.comp T).range ≤ Q.range := LinearMap.range_comp_le_range _ _
  by_contra! hbad
  have he : (Q.comp T).range=Q.range := Submodule.eq_of_le_of_finrank_le hle hbad
  have hker : (Q.comp T).ker=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply hc x
    intro s
    have hl := net_kernel_annihilates_range Q eval T hT x hx
    rw [he] at hl
    exact hl ⟨s,rfl⟩
  have hd := LinearMap.finrank_range_add_finrank_ker (Q.comp T)
  rw [hker,finrank_bot,hV,he] at hd
  omega

theorem net_two_ranges_sum_le_one (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y)
    (hV : Module.finrank K V=3) (hq : Module.finrank K Q.range=2)
    (hc : ConciseNet Q eval) (T U : V→ₗ[K] S)
    (hT : NetCompatible Q eval T) (hU : NetCompatible Q eval U) :
    Module.finrank K ((Q.comp T).range⊔(Q.comp U).range : Submodule K F)≤1 := by
  have ht := net_compatible_range_strict Q eval hV hq.le hc T hT
  have hu := net_compatible_range_strict Q eval hV hq.le hc U hU
  let A := (Q.comp T).ker
  let B := (Q.comp U).ker
  have hdA := LinearMap.finrank_range_add_finrank_ker (Q.comp T)
  have hdB := LinearMap.finrank_range_add_finrank_ker (Q.comp U)
  change Module.finrank K (Q.comp T).range+Module.finrank K A=Module.finrank K V at hdA
  change Module.finrank K (Q.comp U).range+Module.finrank K B=Module.finrank K V at hdB
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h3 := Submodule.finrank_mono (show A⊔B≤⊤ from le_top)
  rw [finrank_top,hV] at h3
  have hpos : 0<Module.finrank K (A⊓B : Submodule K V) := by omega
  have hne : A⊓B≠⊥ := by intro he; rw [he,finrank_bot] at hpos; omega
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  have hle : (Q.comp T).range⊔(Q.comp U).range≤Q.range :=
    sup_le (LinearMap.range_comp_le_range _ _) (LinearMap.range_comp_le_range _ _)
  by_contra! hh
  have he : (Q.comp T).range⊔(Q.comp U).range=Q.range :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hk : Q.range≤(eval x).ker := by
    rw [← he]
    exact sup_le (net_kernel_annihilates_range Q eval T hT x hx.1)
      (net_kernel_annihilates_range Q eval U hU x hx.2)
  exact hx0 (hc x (fun s=>hk ⟨s,rfl⟩))

theorem finrank_preimage_bound (Q : S→ₗ[K] F) (L : Submodule K F) :
    Module.finrank K (L.comap Q)≤Module.finrank K Q.ker+Module.finrank K L := by
  let H := L.comap Q
  let g := Q.comp H.subtype
  have hr : g.range≤L := by rintro x ⟨y,rfl⟩; exact y.property
  let W := g.ker.map H.subtype
  have hW : W≤Q.ker := by rintro x ⟨y,hy,rfl⟩; exact hy
  have hWe := (Submodule.equivMapOfInjective H.subtype Subtype.val_injective g.ker).finrank_eq
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  have h1 := Submodule.finrank_mono hr
  have h2 := Submodule.finrank_mono hW
  change Module.finrank K g.ker=Module.finrank K W at hWe
  change Module.finrank K H≤_
  omega

theorem small_concise_net_common_plane (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y)
    (hV : Module.finrank K V=3) (hS : Module.finrank K S=3)
    (hq : Module.finrank K Q.range≤2) (hc : ConciseNet Q eval) :
    ∃ H : Submodule K S, Module.finrank K H≤2 ∧
      ∀ T : V→ₗ[K] S,NetCompatible Q eval T→T.range≤H := by
  classical
  have hqpos : 0<Module.finrank K Q.range := by
    by_contra! hh
    have hbot : Q.range=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have he : ∀ s : S,Q s=0 := by
      intro s
      have hm : Q s∈Q.range := ⟨s,rfl⟩
      rwa [hbot,Submodule.mem_bot] at hm
    have htop : (⊤ : Submodule K V)=⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro x _
      exact hc x (fun s=>by simp [he])
    have hh : Module.finrank K (⊤ : Submodule K V)=0 := by rw [htop,finrank_bot]
    rw [finrank_top,hV] at hh
    omega
  have hdimQ := LinearMap.finrank_range_add_finrank_ker Q
  rw [hS] at hdimQ
  by_cases hq1 : Module.finrank K Q.range=1
  · refine ⟨Q.ker,by omega,?_⟩
    intro T hT y hy
    obtain ⟨x,rfl⟩ := hy
    have hstrict := net_compatible_range_strict Q eval hV hq hc T hT
    have hbot : (Q.comp T).range=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hm : Q (T x)∈(Q.comp T).range := ⟨x,rfl⟩
    rwa [hbot,Submodule.mem_bot] at hm
  · have hq2 : Module.finrank K Q.range=2 := by omega
    by_cases hne : ∃ T : V→ₗ[K] S,NetCompatible Q eval T∧Module.finrank K (Q.comp T).range=1
    · obtain ⟨T,hT,hTr⟩ := hne
      let L := (Q.comp T).range
      refine ⟨L.comap Q,?_,?_⟩
      · have hb := finrank_preimage_bound Q L
        change Module.finrank K L=1 at hTr
        omega
      · intro U hU y hy
        obtain ⟨x,rfl⟩ := hy
        have hs := net_two_ranges_sum_le_one Q eval hV hq2 hc T U hT hU
        have he : L=(L⊔(Q.comp U).range) := by
          apply Submodule.eq_of_le_of_finrank_le (show L≤(L⊔(Q.comp U).range : Submodule K F) from le_sup_left)
          change Module.finrank K (L⊔(Q.comp U).range : Submodule K F)≤Module.finrank K L
          change Module.finrank K (L⊔(Q.comp U).range : Submodule K F)≤1 at hs
          have hL : Module.finrank K L=1 := hTr
          rw [hL]
          exact hs
        have hle : (Q.comp U).range≤L := le_sup_right.trans (le_of_eq he.symm)
        exact hle ⟨x,rfl⟩
    · refine ⟨Q.ker,by omega,?_⟩
      intro T hT y hy
      obtain ⟨x,rfl⟩ := hy
      have hstrict := net_compatible_range_strict Q eval hV hq hc T hT
      have hT1 : Module.finrank K (Q.comp T).range≠1 := fun hh=>hne ⟨T,hT,hh⟩
      have hbot : (Q.comp T).range=⊥ := Submodule.finrank_eq_zero.mp (by omega)
      have hm : Q (T x)∈(Q.comp T).range := ⟨x,rfl⟩
      rwa [hbot,Submodule.mem_bot] at hm

theorem small_concise_net_block_rank_le_four (Q : S→ₗ[K] F) (eval : V→F→ₗ[K] Y)
    (hV : Module.finrank K V=3) (hS : Module.finrank K S=3)
    (hq : Module.finrank K Q.range≤2) (hc : ConciseNet Q eval)
    (A B C D : V→ₗ[K] S) (hA : NetCompatible Q eval A) (hB : NetCompatible Q eval B)
    (hC : NetCompatible Q eval C) (hD : NetCompatible Q eval D) :
    Module.finrank K (mixedPairBlock A B C D).range≤4 := by
  obtain ⟨H,hH,himage⟩ := small_concise_net_common_plane Q eval hV hS hq hc
  have hle : (mixedPairBlock A B C D).range≤H.prod H := by
    rintro y ⟨⟨u,v⟩,rfl⟩
    exact ⟨H.add_mem (himage A hA ⟨u,rfl⟩) (himage B hB ⟨v,rfl⟩),
      H.add_mem (himage C hC ⟨u,rfl⟩) (himage D hD ⟨v,rfl⟩)⟩
  have hh := Submodule.finrank_mono hle
  rw [(Submodule.prodEquiv H H).finrank_eq,Module.finrank_prod] at hh
  omega

#print axioms net_compatible_range_strict
#print axioms net_two_ranges_sum_le_one
#print axioms small_concise_net_block_rank_le_four
end M3Foundation
