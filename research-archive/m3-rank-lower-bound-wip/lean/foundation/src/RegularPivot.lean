import RectangleEvalCaps
import AnchorCriticalGrowth
import AffinePhysicalPlane
import ConductorPlaneGeometry
/-! The geometric certificate extracted from an actual length-fifteen
pivot rectangle of a hypothetical four-point offender. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor M3Pointcap
variable {K Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype Q] [Fintype S] [Fintype I]
variable [Nonempty Q] [Nonempty S] [DecidableEq I] [DecidableEq Q] [DecidableEq S]

structure RegularPivotCertificate (T : MatrixTape K (Option (Fin 2)) Q S I) (J : Pivot T) (eta : Fin 2→K) where
  phi : (Q→K)≃ₗ[K] (S→K)
  scale : ↥(pivotRetained T J)→K
  scale_ne : ∀ i,scale i≠0
  directions : ↥(pivotRetained T J)→S→K
  direction_scale : ∀ i,∃ c : K,c≠0 ∧ directions i=c • ((pivotTape T J).W i).mulVec eta
  projectivity : ∀ i,((pivotTape T J).W i).mulVec eta=scale i • phi (((pivotTape T J).U i).transpose.mulVec (perp2 eta))
  E : Submodule K (Matrix S S K)
  dimE : Module.finrank K E=6
  H : Submodule K (S→K)
  dimH : Module.finrank K H=2
  first : ↥(pivotRetained T J)
  second : ↥(pivotRetained T J)
  third : ↥(pivotRetained T J)
  H_eq : H=(K ∙ directions first)⊔(K ∙ directions second)
  third_combo : ∃ a b : K,a≠0 ∧ b≠0 ∧ directions third=a • directions first+b • directions second
  support : E≤symmetricColumns H⊔evalSquareSpan directions

/-- Construct the certificate, deriving growth one from the actual
stationary lift and the nine-zero capacity rather than presuming it. -/
theorem exists_regular_pivot
    {T : MatrixTape K (Option (Fin 2)) Q S I} (h : T.IsMinimal)
    (hq : Fintype.card Q=3) (hs : Fintype.card S=3)
    (hr : Fintype.card I=21) (h4 : (pointLabels T).card=4)
    (eta : Fin 2→K) (heta : eta≠0) (J : Pivot T)
    (hgood : rectangleDirectionGood ((pivotTape T J).rotate.rotate) eta) :
    Nonempty (RegularPivotCertificate T J eta) := by
  classical
  let R := (pivotTape T J).rotate.rotate
  have hR : R.BrentExact := (pivotTape_exact h.1 J).rotate.rotate
  have hlen : Fintype.card ↥(pivotRetained T J)=15 := by rw [Fintype.card_coe,pivotRetained_card T J hr h4]
  obtain ⟨u₀,c,hc,hN,h1,hnz⟩ := hR.normalize_mask_at eta hgood.1 hgood.2.2.2.2
  let N := R.rescaleU c
  have h1' : 1∈N.maskSpace eta := ⟨u₀,funext h1⟩
  have heval (i : ↥(pivotRetained T J)) : (N.U i).mulVec eta≠0 := by
    change (((c i)⁻¹ • R.U i).mulVec eta)≠0
    rw [Matrix.smul_mulVec]
    exact smul_ne_zero (inv_ne_zero (hc i)) (hgood.1 i)
  have hclass (i : ↥(pivotRetained T J)) : (equalityClass (N.maskForm eta) i).card≤2 :=
    normalized_equalityClass_le_two hR hs hq (by omega) eta hgood c hc i
  let D := N.conductorD eta
  let E := N.conductorE eta
  let p := N.maskForm eta
  obtain ⟨n,s,w,hn,hw,hδ,hwc,hcomplete⟩ := choose_stationary_anchors p D (zeroRetained T J) hclass
    (fun i x hx hxn hm => rectangle_stationary_word h (by decide) hq hs hr h4 J eta heta u₀ c hc h1 heval hclass i x hx hxn hm)
  have hzc := zeroRetained_card h.1 (by decide) hq hs hr J
  obtain ⟨hd,hde,he,hz,hdz⟩ := hN.rect_critical_window hs (by decide) hq hlen eta heta h1' hnz
  change 5≤Module.finrank K D at hd
  change Module.finrank K D≤Module.finrank K E at hde
  change Module.finrank K E≤6 at he
  change 6≤Module.finrank K D+Module.finrank K (N.conductorZ eta) at hdz
  have hDE : D≤E := conductor_le_productSpan_of_one h1'
  have hact (u : S→K) (x : ↥(pivotRetained T J)→K) (hx : x∈D) :
      diagonalLin (fun i=>p i u) x∈E := mul_mem_productSpan ⟨u,rfl⟩ hx
  have hneq : Module.finrank K D≠Module.finrank K E := by
    intro heq
    have hDE' := Submodule.eq_of_le_of_finrank_eq hDE heq
    have hinv : DiagInvariant p D := by
      intro u x hx
      exact hDE'.symm ▸ hact u x hx
    have hbound := invariant_stationary_finrank_le p s w hδ D hw hinv hcomplete
    rw [Fintype.card_fin] at hbound
    omega
  obtain ⟨hd5,he6,hz1⟩ := critical_window_growth_one hd hde he hz hdz hneq
  have hnzZ : N.conductorZ eta≠⊥ := by intro he; rw [he,finrank_bot] at hz1; omega
  obtain ⟨z,hzmem,hz0⟩ := (Submodule.ne_bot_iff _).mp hnzZ
  obtain ⟨L,Linv,hL,hLinv,hβ⟩ := hN.second_conductor_factor hs (by decide) hq eta (perp2 eta) heta
    (perp2_nonzero heta) (perp2_dot eta) h1' hnz z hzmem hz0
  let phi : (Q→K)≃ₗ[K] (S→K) :=
    { toLinearMap := L.transpose.mulVecLin
      invFun := Linv.transpose.mulVec
      left_inv := by
        intro x
        change Linv.transpose.mulVec (L.transpose.mulVec x)=x
        rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hL,Matrix.transpose_one,Matrix.one_mulVec]
      right_inv := by
        intro x
        change L.transpose.mulVec (Linv.transpose.mulVec x)=x
        rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hLinv,Matrix.transpose_one,Matrix.one_mulVec] }
  have hproj (i : ↥(pivotRetained T J)) : phi ((R.V i).transpose.mulVec (perp2 eta))=z i • ((N.U i).mulVec eta) :=
    N.projectivity_from_second eta (perp2 eta) z L hβ i
  have hz_i (i : ↥(pivotRetained T J)) : z i≠0 := by
    intro hzi
    have hh := hproj i
    rw [hzi,zero_smul] at hh
    exact hgood.2.2.1 i (phi.map_eq_zero_iff.mp hh)
  have hres (i : ↥(pivotRetained T J)) : (R.U i).mulVec eta=(c i/z i) • phi ((R.V i).transpose.mulVec (perp2 eta)) := by
    rw [hproj]
    change (R.U i).mulVec eta=(c i/z i) • (z i • (((c i)⁻¹ • R.U i).mulVec eta))
    rw [Matrix.smul_mulVec,smul_smul,smul_smul]
    have he : c i/(z i)*(z i)*(c i)⁻¹=1 := by field_simp [hc i,hz_i i]
    rw [he,one_smul]
  have hSym := hN.conductor_symmetric_gauge eta (perp2 eta) heta (perp2_nonzero heta) z L hβ
  obtain ⟨uₘ,hmn,hsep⟩ := diagonal_separator p u₀ h1
  let m := N.maskLin eta uₘ
  have hnot : ¬DiagInvariant p E := by
    intro hinv
    have hED : E≤D := by
      intro x hx
      intro m' hm'
      obtain ⟨u,rfl⟩ := hm'
      exact N.conductorE_le_testCode eta (hinv u x hx)
    have hh := Submodule.finrank_mono hED
    omega
  have hgen (H : Submodule K (↥(pivotRetained T J)→K))
      (hh : ∀ u x,x∈D→diagonalLin (fun i=>p i u) x∈H) : E≤H := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,hm,d,hd,rfl⟩
    obtain ⟨u,rfl⟩ := hm
    exact hh u d hd
  obtain ⟨v,ell,hell,hv,hD,hE,hvcard,haff⟩ := anchor_critical_growth p s w hδ hwc D E hw hcomplete hDE
    (by omega) hact hgen hnot uₘ m hmn (fun _=>rfl) hsep
  let a : ↥(pivotRetained T J)→S→K := fun i=>(N.U i).mulVec eta
  obtain ⟨i,j,k,hvi,hvj,hvk,hij,hik,hjk,hHdim,hH,htc⟩ := affine_physical_plane a u₀ uₘ m v
    (fun i=>by simpa [a,← N.maskLin_dot] using h1 i)
    (fun i=>by simp [m,a,N.maskLin_dot]) (by omega)
    (fun u=>by simpa [p,MatrixTape.maskForm,a,N.maskLin_dot] using haff u)
  let H : Submodule K (S→K) := (K ∙ a i)⊔(K ∙ a j)
  let Sg := (N.physicalE eta).map (gaugeRightLin L)
  have hSg : Module.finrank K Sg=6 := by
    rw [← (Submodule.equivMapOfInjective _ (gaugeRightLin_injective L Linv hL) (N.physicalE eta)).finrank_eq]
    exact (hN.finrank_physicalE eta).trans he6
  have hgeom := hN.conductor_plane_geometry eta heta u₀ h1 heval s w hδ hw
    (fun a j hj u=>LinearMap.congr_fun (hwc a j hj) u) m v hmn ell hD H hH L hSym
  exact ⟨{
    phi := phi,scale := fun i=>c i/z i,scale_ne := fun i=>div_ne_zero (hc i) (hz_i i),
    directions := a, direction_scale := fun i=>⟨(c i)⁻¹,inv_ne_zero (hc i),by simp [a,N,R,MatrixTape.rescaleU,Matrix.smul_mulVec,MatrixTape.rotate]⟩,
    projectivity := hres,E := Sg,dimE := hSg,H := H,dimH := hHdim,
    first := i,second := j,third := k,H_eq := rfl,third_combo := htc,support := hgeom }⟩

#print axioms exists_regular_pivot
end M3Native
