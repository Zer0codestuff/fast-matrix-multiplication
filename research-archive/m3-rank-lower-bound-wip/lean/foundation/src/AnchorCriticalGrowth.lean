import ChainNodes
import AnchorDimension
/-! Exact growth-one chain after removing the stationary anchor sections.
The original code is reconstructed as stationary range plus one orbit. -/
open scoped BigOperators
namespace M3Pointcap
open M3Foundation
variable {K I A X : Type*} [Field K] [Fintype I] [Fintype A] [DecidableEq A]
variable [AddCommGroup X] [Module K X]

theorem anchor_critical_growth (p : I→X→ₗ[K] K) (s : A→I) (w : A→I→K)
    (hδ : ∀ a b,w a (s b)=if a=b then 1 else 0)
    (hwclass : ∀ a j,w a j≠0→p j=p (s a))
    (D E : Submodule K (I→K)) (hw : ∀ a,w a∈D)
    (hcomplete : ∀ i x,x∈D→classMask p i x=x→x∈(anchorProjection s w).range)
    (hDE : D≤E) (hgrowth : Module.finrank K E=Module.finrank K D+1)
    (hact : ∀ u x,x∈D→diagonalLin (fun i=>p i u) x∈E)
    (hgen : ∀ H : Submodule K (I→K),(∀ u x,x∈D→diagonalLin (fun i=>p i u) x∈H)→E≤H)
    (hnot : ¬DiagInvariant p E)
    (uₘ : X) (m : I→K) (hm : ∀ i,m i≠0) (hmu : ∀ i,m i=p i uₘ)
    (hsep : ∀ i j,m i=m j↔p i=p j) :
    ∃ (v : I→K) (ell : ℕ),0<ell ∧ v≠0 ∧
      D=(anchorProjection s w).range⊔orbitSpan (diagonalEquiv m hm) v ell ∧
      E=(anchorProjection s w).range⊔orbitSpan (diagonalEquiv m hm) v (ell+1) ∧
      ell+1<(activeNodes m v).card ∧ ∀ u,∃ a b : K,∀ i,v i≠0→p i u=a*m i+b := by
  classical
  let L := anchorProjection s w
  let D₀ := D⊓L.ker
  let E₀ := E⊓L.ker
  have hL : L.range≤D := anchorProjection_range_le s w D hw
  have hsplitD : L.range⊔D₀=D := anchor_split s w hδ D hw
  have hsplitE : L.range⊔E₀=E := anchor_split s w hδ E (fun a=>hDE (hw a))
  have hdisD : Disjoint L.range D₀ := (anchor_disjoint s w hδ).mono_right inf_le_right
  have hdisE : Disjoint L.range E₀ := (anchor_disjoint s w hδ).mono_right inf_le_right
  have hdimD := Submodule.finrank_sup_add_finrank_inf_eq L.range D₀
  rw [hsplitD,hdisD.eq_bot,finrank_bot,add_zero] at hdimD
  have hdimE := Submodule.finrank_sup_add_finrank_inf_eq L.range E₀
  rw [hsplitE,hdisE.eq_bot,finrank_bot,add_zero] at hdimE
  have hdim : Module.finrank K E₀=Module.finrank K D₀+1 := by omega
  have hcomm (u : X) (x : I→K) :
      L (diagonalLin (fun i=>p i u) x)=diagonalLin (fun i=>p i u) (L x) :=
    anchorProjection_commutes s w _ (fun a i hi => LinearMap.congr_fun (hwclass a i hi) u) x
  have hLinv : DiagInvariant p L.range := by
    intro u x hx
    obtain ⟨y,rfl⟩ := hx
    refine ⟨diagonalLin (fun i=>p i u) y,?_⟩
    exact hcomm u y
  have hKinv (u : X) (x : I→K) (hx : x∈L.ker) : diagonalLin (fun i=>p i u) x∈L.ker := by
    apply LinearMap.mem_ker.mpr
    rw [hcomm,LinearMap.mem_ker.mp hx,map_zero]
  have hpos : 0<Module.finrank K D₀ := by
    by_contra hn
    have hbot : D₀=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have he : L.range=D := by simpa [hbot] using hsplitD
    have hh : E≤D := by
      apply hgen D
      intro u x hx
      rw [← he] at hx ⊢
      exact hLinv u x hx
    have hcontra := Submodule.finrank_mono hh
    omega
  have hact₀ (u : X) (x : I→K) (hx : x∈D₀) : diagonalLin (fun i=>p i u) x∈E₀ :=
    ⟨hact u x hx.1,hKinv u x hx.2⟩
  have hinv : ∀ H : Submodule K (I→K),H≤D₀→H.map (diagonalEquiv m hm).toLinearMap≤H→H=⊥ := by
    intro H hH hmap
    apply anchor_no_invariant p s w hδ D m hsep hcomplete H hH
    intro x hx
    exact hmap ⟨x,hx,rfl⟩
  have hmap : D₀.map (diagonalEquiv m hm).toLinearMap≤E₀ := by
    rintro y ⟨x,hx,rfl⟩
    have he := hact₀ uₘ x hx
    change diagonalLin m x∈E₀
    simpa [show m=(fun i=>p i uₘ) from funext hmu] using he
  have hle : D₀⊔D₀.map (diagonalEquiv m hm).toLinearMap≤E₀ := sup_le (inf_le_inf_right _ hDE) hmap
  have hlt : D₀<D₀⊔D₀.map (diagonalEquiv m hm).toLinearMap := by
    apply lt_of_le_of_ne le_sup_left
    intro he
    have hmap' : D₀.map (diagonalEquiv m hm).toLinearMap≤D₀ :=
      le_trans (le_sup_right : D₀.map (diagonalEquiv m hm).toLinearMap≤D₀⊔D₀.map (diagonalEquiv m hm).toLinearMap) (le_of_eq he.symm)
    have hb := hinv D₀ le_rfl hmap'
    rw [hb,finrank_bot] at hpos
    omega
  have hEq : D₀⊔D₀.map (diagonalEquiv m hm).toLinearMap=E₀ := by
    apply Submodule.eq_of_le_of_finrank_le hle
    have hh := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  obtain ⟨v,hv,hchain⟩ := critical_chain_exists (diagonalEquiv m hm) D₀ hpos (by rw [hEq,hdim]) hinv
  let ell := Module.finrank K D₀
  have hchainE : orbitSpan (diagonalEquiv m hm) v (ell+1)=E₀ := by
    rw [orbitSpan_succ_eq_sup_map _ _ ell hpos,hchain,hEq]
  have hnot₀ : ¬DiagInvariant p E₀ := by
    intro hz
    apply hnot
    intro u x hx
    rw [← hsplitE] at hx ⊢
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    change diagonalLin (fun i=>p i u) (a+b)∈L.range⊔E₀
    rw [map_add]
    exact Submodule.add_mem_sup (hLinv u a ha) (hz u b hb)
  obtain ⟨hnodes,haff⟩ := critical_chain_affine p m v hm (fun i j he=>(hsep i j).mp he)
    ell hpos D₀ E₀ hchain hchainE hdim hact₀ hnot₀
  exact ⟨v,ell,hpos,hv,by rw [hchain,hsplitD],by rw [hchainE,hsplitE],hnodes,haff⟩

#print axioms anchor_critical_growth
end M3Pointcap
