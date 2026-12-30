import ChainNodes
import StationaryRepresentative
import ProjectiveSymmetry
import SymmetricColumnBank
import WeakPointCap
/-! A stationary-plus-chain conductor generates only stationary squares
and matrices symmetric in the physical chain plane. -/
open scoped BigOperators Matrix
namespace M3Pointcap
open M3Foundation M3Conductor M3Native
variable {K P Q S I A : Type*} [Field K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I] [Fintype A] [DecidableEq A]
variable [Nonempty Q] [Nonempty P] [Nonempty S] [DecidableEq P] [DecidableEq S]

def supportSubspace (v : I→K) : Submodule K (I→K) where
  carrier := {x | ∀ i,v i=0→x i=0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; change x i+y i=0; rw [hx i hi,hy i hi,add_zero]
  smul_mem' := by intro c x hx i hi; change c*x i=0; rw [hx i hi,mul_zero]

theorem orbitSpan_le_support (m v : I→K) (hm : ∀ i,m i≠0) (ell : ℕ) :
    orbitSpan (diagonalEquiv m hm) v ell≤supportSubspace v := by
  apply orbitSpan_le_of_iterates
  intro j hj i hi
  rw [diagonal_iterate,hi,mul_zero]

def evalSquareSpan (a : I→P→K) : Submodule K (Matrix P P K) :=
  Submodule.span K (Set.range (fun i=>Matrix.vecMulVec (a i) (a i)))

theorem symmetric_outer_square (a b : P→K) (ha : a≠0)
    (h : (Matrix.vecMulVec a b).transpose=Matrix.vecMulVec a b) :
    ∃ c : K,Matrix.vecMulVec a b=c • Matrix.vecMulVec a a := by
  have hcross (i j : P) : a i*b j=a j*b i := by
    have hh := congrFun (congrFun h j) i
    exact hh
  obtain ⟨c,hc⟩ := proportional_of_cross ha hcross
  refine ⟨c,?_⟩
  ext i j
  simp [Matrix.vecMulVec_apply,hc]
  ring

theorem _root_.M3Foundation.MatrixTape.BrentExact.chain_response_cols
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (heta : eta≠0)
    (H : Submodule K (P→K)) (v d : I→K) (hd : d∈T.conductorD eta)
    (hsupp : d∈supportSubspace v)
    (hH : ∀ i,v i≠0→(T.U i).mulVec eta∈H)
    (C : (P→K)→Matrix P S K) (hC : ∀ u i,T.gamma (C u) i=T.maskLin eta u i*d i) :
    ∀ u s,(fun p=>C u p s)∈H := by
  classical
  intro u s
  by_contra hn
  obtain ⟨f,hf,hHf⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨r,hr⟩ := dotLin_surjective f
  have hCr : C r=0 := by
    apply h.gammaLin_injective
    funext i
    rw [MatrixTape.gammaLin_apply,hC,map_zero]
    by_cases hv : v i=0
    · simp [hsupp i hv]
    · have hz := LinearMap.mem_ker.mp (hHf (hH i hv))
      have hdot := LinearMap.congr_fun hr ((T.U i).mulVec eta)
      change dotProduct r ((T.U i).mulVec eta)=f ((T.U i).mulVec eta) at hdot
      rw [T.maskLin_dot,hdot,hz,zero_mul]
      rfl
  have hh := h.conductor_reciprocity eta heta d C hC u r
  rw [hCr,Matrix.vecMul_zero] at hh
  have hdot := LinearMap.congr_fun hr (fun p=>C u p s)
  change (Matrix.vecMul r (C u)) s=f (fun p=>C u p s) at hdot
  rw [hh] at hdot
  exact hf hdot.symm

/-- Generic output geometry of the first conductor after its critical
chain splitting. Only the actual exact conductor and prior proved
stationary/chain structure enter this theorem. -/
theorem _root_.M3Foundation.MatrixTape.BrentExact.conductor_plane_geometry
    {T : MatrixTape K P Q S I} (h : T.BrentExact) (eta : Q→K) (heta : eta≠0)
    (u₀ : P→K) (h1 : ∀ i,T.maskLin eta u₀ i=1)
    (heval : ∀ i,(T.U i).mulVec eta≠0)
    (s : A→I) (w : A→I→K)
    (hδ : ∀ a b,w a (s b)=if a=b then 1 else 0)
    (hw : ∀ a,w a∈T.conductorD eta)
    (hwclass : ∀ a j,w a j≠0→∀ u,T.maskLin eta u j=T.maskLin eta u (s a))
    (m v : I→K) (hm : ∀ i,m i≠0) (ell : ℕ)
    (hD : T.conductorD eta=(anchorProjection s w).range⊔orbitSpan (diagonalEquiv m hm) v ell)
    (H : Submodule K (P→K)) (hH : ∀ i,v i≠0→(T.U i).mulVec eta∈H)
    (L : Matrix S P K) (hSym : T.physicalE eta≤symRightSpace L) :
    (T.physicalE eta).map (gaugeRightLin L)≤
      symmetricColumns H⊔evalSquareSpan (fun i=>(T.U i).mulVec eta) := by
  classical
  let Target := symmetricColumns H⊔evalSquareSpan (fun i=>(T.U i).mulVec eta)
  let F := Target.comap (gaugeRightLin L)
  have hE : T.conductorE eta≤F.map T.gammaLin := by
    apply Submodule.span_le.mpr
    rintro z ⟨m, hm', d, hd, rfl⟩
    obtain ⟨u,rfl⟩ := hm'
    let W := (F.map T.gammaLin).comap (diagonalLin (fun i=>T.maskLin eta u i))
    have hW : T.conductorD eta≤W := by
      rw [hD]
      apply sup_le
      · apply anchorProjection_range_le s w W
        intro a
        have hwa : w a (s a)≠0 := by simp [hδ]
        obtain ⟨b,hb,hC⟩ := h.stationary_rep_outer eta heta u₀ h1 (w a) (hw a) (s a) hwa
          (fun j hj u=>hwclass a j hj u)
        let C := Matrix.vecMulVec ((T.U (s a)).mulVec eta) b
        have hC' : C∈T.physicalE eta := by
          change T.gammaLin C∈T.conductorE eta
          rw [show T.gammaLin C=w a from hC]
          exact conductor_le_productSpan_of_one (N:=T.testCode) (show 1∈T.maskSpace eta from ⟨u₀,funext h1⟩) (hw a)
        have hsC := hSym hC'
        change (C*L).transpose=C*L at hsC
        rw [show C=Matrix.vecMulVec ((T.U (s a)).mulVec eta) b from rfl,Matrix.vecMulVec_mul] at hsC
        obtain ⟨c,hc⟩ := symmetric_outer_square ((T.U (s a)).mulVec eta) (Matrix.vecMul b L) (heval (s a)) hsC
        have hF : C∈F := by
          change C*L∈Target
          rw [show C=Matrix.vecMulVec ((T.U (s a)).mulVec eta) b from rfl,Matrix.vecMulVec_mul,hc]
          apply (le_sup_right : evalSquareSpan _≤Target)
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s a,rfl⟩)
        change (fun i=>T.maskLin eta u i*w a i)∈F.map T.gammaLin
        refine ⟨T.maskLin eta u (s a) • C,F.smul_mem _ hF,?_⟩
        rw [map_smul,show T.gammaLin C=w a from hC]
        funext i
        by_cases hi : w a i=0
        · simp [hi]
        · simp [hwclass a i hi u]
      · intro d hd'
        have hdD : d∈T.conductorD eta := hD.symm ▸ (le_sup_right : orbitSpan _ v ell≤_) hd'
        obtain ⟨C,hC⟩ := T.exists_conductor_rep eta d hdD
        have hsupp := orbitSpan_le_support m v hm ell hd'
        have hcols := h.chain_response_cols eta heta H v d hdD hsupp hH C hC
        have hCu : C u∈T.physicalE eta := by
          change T.gammaLin (C u)∈T.conductorE eta
          have he : T.gammaLin (C u)=T.maskLin eta u*d := funext (hC u)
          rw [he]
          exact mul_mem_productSpan (⟨u,rfl⟩ : T.maskLin eta u∈T.maskSpace eta) hdD
        have hF : C u∈F := by
          change C u*L∈Target
          apply (le_sup_left : symmetricColumns H≤Target)
          refine ⟨hSym hCu,?_⟩
          intro p
          have he : (fun q=>(C u*L) q p)=(∑ s : S,L s p • (fun q=>C u q s)) := by
            funext q
            simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]
          rw [he]
          exact H.sum_mem (fun s hs=>H.smul_mem _ (hcols u s))
        exact ⟨C u,hF,funext (hC u)⟩
    exact hW hd
  rintro C ⟨B,hB,rfl⟩
  have hmem := hE hB
  obtain ⟨B',hB',he⟩ := hmem
  have he' : B'=B := h.gammaLin_injective he
  subst B'
  exact hB'

#print axioms orbitSpan_le_support
#print axioms symmetric_outer_square
#print axioms MatrixTape.BrentExact.chain_response_cols
#print axioms MatrixTape.BrentExact.conductor_plane_geometry
end M3Pointcap
