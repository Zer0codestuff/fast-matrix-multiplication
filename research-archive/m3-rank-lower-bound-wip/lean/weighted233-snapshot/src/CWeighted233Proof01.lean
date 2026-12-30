import CoefficientMaps
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Canonical source body: Weighted233Chart -/

/-! Exact generic-weighted coordinates for the sole residual 233 graph.
The chart is a literal normal-form premise; physical gauge extraction
and exclusion are separate theorems. In particular no a=1 assumption. -/
open scoped BigOperators Matrix
namespace M3Weighted233
open M3Foundation
universe u
variable {K:Type u} [Field K]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Mat3 (K:Type u):=Matrix (Fin 3) (Fin 3) K
abbrev Vec3 (K:Type u):=Fin 3→K
abbrev Slots:=Fin 6 ⊕ (Fin 9 ⊕ (Fin 3 ⊕ Fin 3))

def basisE (i:Fin 3):Vec3 K:=fun j=>if j=i then 1 else 0
def dyad (v w:Vec3 K):Mat3 K:=Matrix.vecMulVec v w
def Bmat :Mat3 K:=!![1,1,1;0,1,0;1,0,0]
def Binv :Mat3 K:=!![0,0,1;0,1,0;1,-1,-1]
def Tcol (a:K):Mat3 K:=!![0,1,1;1,0,1;1,a,0]
def Lnum (a:K):Mat3 K:=!![-a,a,1;1,-1,1;a,1,-1]
def Lmat (a:K):Mat3 K:=(1+a)⁻¹ • Lnum a

def Nmat (a:K):Mat3 K:=!![-1,-1,a;-a,-a,-a;1,-a,-a]
def Hmat (a:K):Mat3 K:=!![-1,-1,a⁻¹;-a⁻¹,-a⁻¹,-a⁻¹;1,-a⁻¹,-a⁻¹]
def rowRatio (a:K):Vec3 K:=![-1,-a⁻¹,-1]
def colRatio (a:K):Vec3 K:=![-1,-1,-a⁻¹]
def firstOther :Fin 3→Fin 3:=![1,0,0]
def secondOther :Fin 3→Fin 3:=![2,2,1]

def rowSign (a:K) (r i:Fin 3):K:=if i=firstOther r then 1 else rowRatio a r
def colSign (a:K) (s h:Fin 3):K:=if h=firstOther s then 1 else colRatio a s

def correction (a:K) (r s i h:Fin 3):K:=
  if r=h ∧ s=i ∧ h≠i then if h=1 ∧ i=2 then a⁻¹ else 1 else 0

def primaryDelta (a:K):Fin 3→Fin 3→K:=!![0,a,-1;a⁻¹,0,-1;1,-a⁻¹,0]
def mirrorDelta (a:K):Fin 3→Fin 3→K:=!![0,1,-a;1,0,-a⁻¹;a⁻¹,-1,0]

@[simp] theorem Bmat_Binv : (Bmat:Mat3 K)*Binv=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat,Binv,Matrix.mul_apply,Fin.sum_univ_three] <;> ring
@[simp] theorem Binv_Bmat : (Binv:Mat3 K)*Bmat=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat,Binv,Matrix.mul_apply,Fin.sum_univ_three] <;> ring

theorem Lmat_Tcol (a:K) (ha1:1+a≠0) : Lmat a*Tcol a=1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Lmat,Lnum,Tcol,Matrix.mul_apply,Fin.sum_univ_three] <;> field_simp [ha1] <;> ring

theorem Tcol_Lmat (a:K) (ha1:1+a≠0) : Tcol a*Lmat a=1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Lmat,Lnum,Tcol,Matrix.mul_apply,Fin.sum_univ_three] <;> field_simp [ha1] <;> ring

theorem Nmat_Hmat (a:K) (ha:a≠0) (r s:Fin 3) : Nmat a r s*Hmat a r s=1 := by
  fin_cases r <;> fin_cases s <;> simp [Nmat,Hmat,ha]

theorem Nmat_ne_zero (a:K) (ha:a≠0) (r s:Fin 3) : Nmat a r s≠0 := by
  intro hz; have he:=Nmat_Hmat a ha r s; rw [hz,zero_mul] at he; exact zero_ne_one he

theorem firstOther_ne (r:Fin 3):firstOther r≠r := by fin_cases r <;> decide
theorem secondOther_ne (r:Fin 3):secondOther r≠r := by fin_cases r <;> decide
theorem other_ne (r:Fin 3):firstOther r≠secondOther r := by fin_cases r <;> decide

theorem other_cases (r i:Fin 3) (hi:i≠r) : i=firstOther r ∨ i=secondOther r := by
  fin_cases r <;> fin_cases i <;> simp [firstOther,secondOther] at *

set_option maxHeartbeats 500000 in
/-- The corrected 36-cell weighted quotient, including the a⁻¹
triangle contribution at row1/column2. -/
theorem block_numerator (a:K) (ha:a≠0)
    (r s i h:Fin 3) (hi:i≠r) (hh:h≠s) :
    Lnum a h i-(1+a)*correction a r s i h = Nmat a r s*rowSign a r i*colSign a s h := by
  rcases other_cases r i hi with hri|hri <;> rcases other_cases s h hh with hhs|hhs <;>
    rw [hri,hhs] <;> fin_cases r <;> fin_cases s <;>
    simp [Lnum,correction,Nmat,rowSign,colSign,firstOther,secondOther,rowRatio,colRatio,ha] <;>
    field_simp [ha] <;> ring

theorem block_weight (a:K) (ha:a≠0) (ha1:1+a≠0)
    (r s i h:Fin 3) (hi:i≠r) (hh:h≠s) :
    Lmat a h i-correction a r s i h = (1+a)⁻¹*Nmat a r s*rowSign a r i*colSign a s h := by
  have he:=block_numerator a ha r s i h hi hh
  change (1+a)⁻¹ * Lnum a h i-correction a r s i h=_
  calc
    _ = (1+a)⁻¹*(Lnum a h i-(1+a)*correction a r s i h) := by field_simp [ha1] <;> ring
    _ = _ := by rw [he]; ring

theorem primaryDelta_eq (a:K) (ha:a≠0) (i s:Fin 3) (hsi:s≠i) :
    Lnum a (firstOther s) i*Hmat a i s=primaryDelta a i s := by
  fin_cases i <;> fin_cases s <;> simp [Lnum,Hmat,firstOther,primaryDelta] at * <;> field_simp [ha] <;> ring

theorem mirrorDelta_eq (a:K) (ha:a≠0) (h r:Fin 3) (hrh:r≠h) :
    Lnum a h (firstOther r)*Hmat a r h=mirrorDelta a h r := by
  fin_cases h <;> fin_cases r <;> simp [Lnum,Hmat,firstOther,mirrorDelta] at * <;> field_simp [ha] <;> ring

theorem principal_mask (a:K) (ha:a≠0) (i j:Fin 3) :
    Hmat a i i*Hmat a j j=Hmat a i j*Hmat a j i := by
  fin_cases i <;> fin_cases j <;> simp [Hmat] <;> field_simp [ha] <;> ring

structure Params (K:Type u) where
  a : K
  b : K
  c : K
  d : K
  e : K

def Params.triH (_:Params K):Fin 6→Fin 3:=![0,2,0,1,1,2]
def Params.triI (_:Params K):Fin 6→Fin 3:=![2,0,1,0,2,1]
def Params.triScale (C:Params K):Fin 6→K:=![1,1,1,1,C.a⁻¹,1]
def Params.triU (C:Params K) (j:Fin 6):Mat3 K:=
  C.triScale j • dyad (basisE (C.triI j)) (Bmat (C.triH j))
def Params.triVCol (C:Params K):Fin 6→Vec3 K:=
  ![basisE 0,basisE 0,basisE 1,basisE 1,![-C.e,1,-1+C.e],![-1,C.d,1-C.d]]
def Params.triV (C:Params K) (j:Fin 6):Mat3 K:=dyad (C.triVCol j) (basisE (C.triI j))
def Params.triWRow (C:Params K):Fin 6→Vec3 K:=
  ![![1,0,1],![1,0,1],![1,1,0],![1,1,0],![0,-C.b,1],![0,-1,C.c]]
def Params.triW (C:Params K) (j:Fin 6):Mat3 K:=
  dyad (fun h=>Tcol C.a h (C.triH j)) (C.triWRow j)
def Params.bSoloU (C:Params K):Fin 3→Mat3 K:=
  ![dyad ![-1,1,1] ![1,1,1],dyad ![1,-1,-C.b] (basisE 1),dyad ![1,-C.c,-1] (basisE 0)]
def Params.bSoloW (C:Params K):Fin 3→Mat3 K:=
  ![dyad ![0,1,1] ![-1,0,0],dyad ![1,0,C.a] ![0,-1,0],dyad ![1,1,0] (basisE 2)]
def Params.cSoloU (C:Params K):Fin 3→Mat3 K:=
  ![dyad (basisE 0) (basisE 2),dyad (basisE 1) ![1-C.d,0,1],dyad (basisE 2) ![0,1-C.e,1]]
def Params.cSoloV (_:Params K):Fin 3→Mat3 K:=
  ![dyad (basisE 2) (basisE 0),dyad ![0,1,-1] (basisE 1),dyad ![-1,0,1] (basisE 2)]
def Params.oldA_V (C:Params K):Fin 2→Mat3 K:=
  ![dyad (basisE 0) ![-1,1,-1],dyad (basisE 1) ![C.a,1,-1]]
def Params.oldA_W (_:Params K):Fin 2→Mat3 K:=
  ![dyad (basisE 1) ![1,0,1],dyad ![0,0,-1] ![1,1,0]]

/-- Literal chart with all unspecified held factors genuinely arbitrary.
Residual labels 0,1 correspond old Asolos, 2..8 to unknown labels. -/
structure Chart (K:Type u) [Field K] where
  P:Params K
  residual:MatrixTape K (Fin 3) (Fin 3) (Fin 3) (Fin 9)
  bSoloV:Fin 3→Mat3 K
  cSoloW:Fin 3→Mat3 K

def Chart.tape (C:Chart K):MatrixTape K (Fin 3) (Fin 3) (Fin 3) Slots :=
  ⟨Sum.elim C.P.triU (Sum.elim C.residual.U (Sum.elim C.P.bSoloU C.P.cSoloU)),
   Sum.elim C.P.triV (Sum.elim C.residual.V (Sum.elim C.bSoloV C.P.cSoloV)),
   Sum.elim C.P.triW (Sum.elim C.residual.W (Sum.elim C.P.bSoloW C.cSoloW))⟩

def Chart.oldAExact (C:Chart K):Prop:=
  ∀ i:Fin 2,C.residual.V ⟨i.val,by omega⟩=C.P.oldA_V i ∧
    C.residual.W ⟨i.val,by omega⟩=C.P.oldA_W i

#print axioms Bmat_Binv
#print axioms Binv_Bmat
#print axioms Lmat_Tcol
#print axioms Tcol_Lmat
#print axioms Nmat_Hmat
#print axioms block_numerator
#print axioms block_weight
#print axioms primaryDelta_eq
#print axioms mirrorDelta_eq
#print axioms principal_mask
end M3Weighted233

/-! Canonical source body: Weighted233Projection -/

/-! Native weighted projection identity for the exact 233 chart.
Residual labels are nine; six triangle terms have known weights and
six solo terms have a literal one-coordinate held factor. -/
open scoped BigOperators Matrix
namespace M3Weighted233
open M3Foundation
universe u
variable {K:Type u} [Field K]
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev triSlot (j:Fin 6):Slots:=Sum.inl j
abbrev resSlot (j:Fin 9):Slots:=Sum.inr (Sum.inl j)
abbrev bSlot (j:Fin 3):Slots:=Sum.inr (Sum.inr (Sum.inl j))
abbrev cSlot (j:Fin 3):Slots:=Sum.inr (Sum.inr (Sum.inr j))

def Chart.Vbar (C:Chart K) (j:Slots):Mat3 K:=Bmat*C.tape.V j
def Chart.Wbar (C:Chart K) (j:Slots):Mat3 K:=Lmat C.P.a*C.tape.W j
def Chart.M (A:Mat3 K):Mat3 K:=Bmat*A

theorem transformed_native_slice {I:Type*} [Fintype I]
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (hT:T.BrentExact)
    (A B L:Mat3 K) (r i h s:Fin 3) :
    ∑ j,T.alpha A j*(B*T.V j) r i*(L*T.W j) h s=L h i*(B*A) r s := by
  classical
  calc
    _ = ∑ j,∑ q:Fin 3,∑ p:Fin 3,B r q*L h p*(T.alpha A j*T.V j q i*T.W j p s) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Matrix.mul_apply,Matrix.mul_apply,mul_assoc,Finset.sum_mul_sum]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q hq
      apply Finset.sum_congr rfl; intro p hp
      ring
    _ = ∑ q:Fin 3,∑ p:Fin 3,B r q*L h p*(∑ j,T.alpha A j*T.V j q i*T.W j p s) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q hq
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = ∑ q:Fin 3,∑ p:Fin 3,B r q*L h p*(if i=p then A q s else 0) := by
      simp_rw [hT.alpha_slice A]
    _ = ∑ q:Fin 3,B r q*L h i*A q s := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [mul_ite,eq_comm]
    _ = _ := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q hq; ring

theorem Lmat_column (a:K) (ha1:1+a≠0) (j:Fin 3) :
    (Lmat a).mulVec (fun h=>Tcol a h j)=basisE j := by
  funext k
  change (Lmat a*Tcol a) k j=basisE j k
  rw [Lmat_Tcol a ha1]
  simp [basisE,Matrix.one_apply]

def Params.triVColBar (C:Params K):Fin 6→Vec3 K:=
  ![![1,0,1],![1,0,1],![1,1,0],![1,1,0],![0,1,-C.e],![0,C.d,-1]]
def triSign :Fin 6→K:=![1,1,1,1,1,-1]
def sigma :Fin 3→K:=![1,1,-1]
def tau :Fin 3→K:=![-1,-1,1]

theorem tri_alpha (C:Chart K) (A:Mat3 K) (j:Fin 6) :
    C.tape.alpha A (triSlot j)=C.P.triScale j*((Bmat:Mat3 K)*A) (C.P.triH j) (C.P.triI j) := by
  fin_cases j <;> simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Chart.tape,triSlot,
    Params.triU,Params.triScale,Params.triH,Params.triI,dyad,basisE,Bmat,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three] <;> ring

theorem tri_Vbar (C:Chart K) (j:Fin 6) : C.Vbar (triSlot j)=dyad (C.P.triVColBar j) (basisE (C.P.triI j)) := by
  have hh:Bmat.mulVec (C.P.triVCol j)=C.P.triVColBar j:=by
    funext r
    fin_cases j <;> fin_cases r <;>
      simp [Params.triVCol,Params.triVColBar,Bmat,basisE,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> ring
  change Bmat*dyad (C.P.triVCol j) (basisE (C.P.triI j))=_
  rw [dyad,Matrix.mul_vecMulVec,hh]
  rfl

theorem tri_Wbar (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 6) :
    C.Wbar (triSlot j)=dyad (basisE (C.P.triH j)) (C.P.triWRow j) := by
  change Lmat C.P.a * dyad (fun h=>Tcol C.P.a h (C.P.triH j)) (C.P.triWRow j)=_
  rw [dyad,Matrix.mul_vecMulVec,Lmat_column C.P.a ha1]
  rfl

theorem b_Wbar (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 3) :
    C.Wbar (bSlot j)=tau (K:=K) j • dyad (basisE j) (basisE j) := by
  have he:C.P.bSoloW j=dyad (fun h=>Tcol C.P.a h j) (tau (K:=K) j • basisE j) := by
    ext h s; fin_cases j <;> fin_cases h <;> fin_cases s <;>
      simp [Params.bSoloW,Tcol,tau,dyad,basisE,Matrix.vecMulVec_apply]
  change Lmat C.P.a*C.P.bSoloW j=_
  rw [he,dyad,Matrix.mul_vecMulVec,Lmat_column C.P.a ha1]
  ext h s; simp [dyad,Matrix.vecMulVec_apply,mul_left_comm,mul_comm] <;> ring

theorem c_Vbar (C:Chart K) (j:Fin 3) :
    C.Vbar (cSlot j)=sigma (K:=K) j • dyad (basisE j) (basisE j) := by
  let c:Fin 3→Vec3 K:=![basisE 2,![0,1,-1],![-1,0,1]]
  have he:C.P.cSoloV j=dyad (c j) (basisE j):=by fin_cases j <;> rfl
  have hh:(Bmat:Mat3 K).mulVec (c j)=sigma (K:=K) j • basisE j:=by
    funext r
    fin_cases j <;> fin_cases r <;>
      simp [c,Bmat,sigma,basisE,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  change Bmat*C.P.cSoloV j=_
  rw [he,dyad,Matrix.mul_vecMulVec,hh]
  ext r i
  simp [dyad,Matrix.vecMulVec_apply,mul_assoc]

theorem tri_Vbar_off (C:Chart K) (j:Fin 6) (r i:Fin 3) (hri:r≠i) :
    C.Vbar (triSlot j) r i=if r=C.P.triH j ∧ i=C.P.triI j then triSign j else 0 := by
  rw [tri_Vbar]
  fin_cases j <;> fin_cases r <;> fin_cases i <;>
    simp [Params.triVColBar,Params.triH,Params.triI,triSign,dyad,basisE,Matrix.vecMulVec_apply] at *

theorem tri_Wbar_off (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 6) (h s:Fin 3) (hhs:h≠s) :
    C.Wbar (triSlot j) h s=if h=C.P.triH j ∧ s=C.P.triI j then triSign j else 0 := by
  rw [tri_Wbar C ha1]
  fin_cases j <;> fin_cases h <;> fin_cases s <;>
    simp [Params.triWRow,Params.triH,Params.triI,triSign,dyad,basisE,Matrix.vecMulVec_apply] at *

def Chart.resSlice (C:Chart K) (A:Mat3 K) (r i h s:Fin 3):K:=
  ∑ j:Fin 9,C.tape.alpha A (resSlot j)*C.Vbar (resSlot j) r i*C.Wbar (resSlot j) h s
def Chart.triSlice (C:Chart K) (A:Mat3 K) (r i h s:Fin 3):K:=
  ∑ j:Fin 6,C.tape.alpha A (triSlot j)*C.Vbar (triSlot j) r i*C.Wbar (triSlot j) h s
def Chart.bSlice (C:Chart K) (A:Mat3 K) (r i h s:Fin 3):K:=
  ∑ j:Fin 3,C.tape.alpha A (bSlot j)*C.Vbar (bSlot j) r i*C.Wbar (bSlot j) h s
def Chart.cSlice (C:Chart K) (A:Mat3 K) (r i h s:Fin 3):K:=
  ∑ j:Fin 3,C.tape.alpha A (cSlot j)*C.Vbar (cSlot j) r i*C.Wbar (cSlot j) h s

theorem split_native_slice (C:Chart K) (hT:C.tape.BrentExact) (A:Mat3 K) (r i h s:Fin 3) :
    C.resSlice A r i h s=Lmat C.P.a h i*((Bmat:Mat3 K)*A) r s-C.triSlice A r i h s-C.bSlice A r i h s-C.cSlice A r i h s := by
  have he:=transformed_native_slice hT A Bmat (Lmat C.P.a) r i h s
  change (∑ j:Slots,C.tape.alpha A j*C.Vbar j r i*C.Wbar j h s)=_ at he
  simp only [Slots,Fintype.sum_sum_type] at he
  change C.triSlice A r i h s+(C.resSlice A r i h s+(C.bSlice A r i h s+C.cSlice A r i h s))=_ at he
  linear_combination he

theorem bSlice_off (C:Chart K) (ha1:1+C.P.a≠0) (A:Mat3 K) (r i h s:Fin 3) (hhs:h≠s) :
    C.bSlice A r i h s=0 := by
  unfold Chart.bSlice
  simp_rw [b_Wbar C ha1]
  have he:∀ j:Fin 3,(tau (K:=K) j • dyad (basisE j) (basisE j) : Mat3 K) h s=0 := by
    intro j; by_cases hj:h=j <;> by_cases hj':s=j <;> simp [dyad,basisE,Matrix.vecMulVec_apply,hj,hj'] at *
  simp [he]

theorem cSlice_off (C:Chart K) (A:Mat3 K) (r i h s:Fin 3) (hri:r≠i) :
    C.cSlice A r i h s=0 := by
  unfold Chart.cSlice
  simp_rw [c_Vbar C]
  have he:∀ j:Fin 3,(sigma (K:=K) j • dyad (basisE j) (basisE j) : Mat3 K) r i=0 := by
    intro j; by_cases hj:r=j <;> by_cases hj':i=j <;> simp [dyad,basisE,Matrix.vecMulVec_apply,hj,hj'] at *
  simp [he]

set_option maxHeartbeats 600000 in
theorem triSlice_off (C:Chart K) (ha1:1+C.P.a≠0) (A:Mat3 K) (r i h s:Fin 3)
    (hri:r≠i) (hhs:h≠s) :
    C.triSlice A r i h s=correction C.P.a r s i h*((Bmat:Mat3 K)*A) r s := by
  unfold Chart.triSlice
  simp_rw [tri_alpha,tri_Vbar_off C _ r i hri,tri_Wbar_off C ha1 _ h s hhs]
  fin_cases r <;> fin_cases i <;> fin_cases h <;> fin_cases s <;>
    simp [Fin.sum_univ_succ,Params.triH,Params.triI,Params.triScale,triSign,correction] at * <;> ring

/-- The nine residual slots satisfy the exact weighted quotient. -/
theorem residual_weighted_slice (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (A:Mat3 K) (r i h s:Fin 3)
    (hri:r≠i) (hhs:h≠s) :
    C.resSlice A r i h s=(1+C.P.a)⁻¹*Nmat C.P.a r s*rowSign C.P.a r i*colSign C.P.a s h*((Bmat:Mat3 K)*A) r s := by
  rw [split_native_slice C hT,triSlice_off C ha1 _ _ _ _ _ hri hhs,
    bSlice_off C ha1 _ _ _ _ _ hhs,cSlice_off C _ _ _ _ _ hri,sub_zero,sub_zero,← sub_mul]
  rw [block_weight C.P.a ha ha1 r s i h (Ne.symm hri) hhs]

#print axioms transformed_native_slice
#print axioms Lmat_column
#print axioms tri_alpha
#print axioms tri_Vbar
#print axioms tri_Wbar
#print axioms b_Wbar
#print axioms c_Vbar
#print axioms tri_Vbar_off
#print axioms tri_Wbar_off
#print axioms split_native_slice
#print axioms bSlice_off
#print axioms cSlice_off
#print axioms triSlice_off
#print axioms residual_weighted_slice
end M3Weighted233

/-! Canonical source body: Weighted233Basis -/

/-! Residual rank-nine dual selectors from the exact selected weighted
projection. All nine coordinate dyads form a genuine physical matrix
basis; no generic a=1 or unsupported independent U premise. -/
open scoped BigOperators Matrix
namespace M3Weighted233
open M3Foundation
universe u
variable {K:Type u} [Field K]
set_option linter.unusedSimpArgs false

def Chart.uvec (C:Chart K) (j:Fin 9):Vec3 K:=fun r=>C.Vbar (resSlot j) r (firstOther r)
def Chart.vvec (C:Chart K) (j:Fin 9):Vec3 K:=fun s=>C.Wbar (resSlot j) (firstOther s) s
def Chart.product (C:Chart K) (j:Fin 9):Mat3 K:=dyad (C.uvec j) (C.vvec j)
def Chart.weighted (C:Chart K) (A:Mat3 K):Mat3 K:=fun r s=>(1+C.P.a)⁻¹*Nmat C.P.a r s*((Bmat:Mat3 K)*A) r s
def Chart.inverseWeightedMatrix (C:Chart K) (M:Mat3 K):Mat3 K:=fun r s=>Hmat C.P.a r s*M r s
def Chart.testOf (C:Chart K) (M:Mat3 K):Mat3 K:=
  (Binv:Mat3 K)*((1+C.P.a) • C.inverseWeightedMatrix M)
def Chart.selector (C:Chart K) (j:Fin 9):Mat3 K:=C.testOf (C.product j)

theorem M_testOf (C:Chart K) (M:Mat3 K) :
    (Bmat:Mat3 K)*C.testOf M=(1+C.P.a) • C.inverseWeightedMatrix M := by
  unfold Chart.testOf
  rw [← Matrix.mul_assoc,Bmat_Binv,Matrix.one_mul]

theorem weighted_testOf (C:Chart K) (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (M:Mat3 K) : C.weighted (C.testOf M)=M := by
  ext r s
  change (1+C.P.a)⁻¹*Nmat C.P.a r s*((Bmat:Mat3 K)*C.testOf M) r s=M r s
  rw [M_testOf]
  change (1+C.P.a)⁻¹*Nmat C.P.a r s*((1+C.P.a)*(Hmat C.P.a r s*M r s))=M r s
  calc
    _=((1+C.P.a)⁻¹*(1+C.P.a))*(Nmat C.P.a r s*Hmat C.P.a r s)*M r s:=by ring
    _=_:=by rw [inv_mul_cancel₀ ha1,Nmat_Hmat C.P.a ha]; ring

theorem selected_weighted_identity (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (A:Mat3 K) :
    ∑ j:Fin 9,C.tape.alpha A (resSlot j) • C.product j=C.weighted A := by
  ext r s
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Chart.product,dyad,
    Matrix.vecMulVec_apply,Chart.uvec,Chart.vvec,Chart.weighted,← mul_assoc]
  change C.resSlice A r (firstOther r) (firstOther s) s=_
  rw [residual_weighted_slice C hT ha ha1 A r (firstOther r) (firstOther s) s
      (Ne.symm (firstOther_ne r)) (firstOther_ne s)]
  simp [rowSign,colSign]

theorem products_span_top (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) :
    Submodule.span K (Set.range C.product)=⊤ := by
  apply top_unique
  intro M hM
  rw [← weighted_testOf C ha ha1 M,← selected_weighted_identity C hT ha ha1 (C.testOf M)]
  exact Submodule.sum_mem _ (fun j hj=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩))

theorem products_independent (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) : LinearIndependent K C.product := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [products_span_top C hT ha ha1]
  · simp [Module.finrank_matrix]

theorem uvec_nonzero (C:Chart K) (hli:LinearIndependent K C.product) (j:Fin 9):C.uvec j≠0 := by
  intro hz; apply hli.ne_zero j; simp [Chart.product,dyad,hz]
theorem vvec_nonzero (C:Chart K) (hli:LinearIndependent K C.product) (j:Fin 9):C.vvec j≠0 := by
  intro hz; apply hli.ne_zero j; simp [Chart.product,dyad,hz]

/-- Dual selectors really isolate precisely one of the nine residual
labels. This follows from the basis identity, not from an assumed
Brent coefficient interpolation. -/
theorem selector_coeff (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j k:Fin 9) :
    C.tape.alpha (C.selector j) (resSlot k)=if k=j then 1 else 0 := by
  classical
  have hli:=products_independent C hT ha ha1
  have he:=selected_weighted_identity C hT ha ha1 (C.selector j)
  change (∑ l:Fin 9,C.tape.alpha (C.selector j) (resSlot l) • C.product l)=C.weighted (C.testOf (C.product j)) at he
  rw [weighted_testOf C ha ha1] at he
  have hj:(∑ l:Fin 9,(if l=j then (1:K) else 0) • C.product l)=C.product j:=by simp [ite_smul]
  have hz:(∑ l:Fin 9,(C.tape.alpha (C.selector j) (resSlot l)-(if l=j then 1 else 0)) • C.product l)=0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib,he,hj,sub_self]
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hli) _ hz k)

theorem selector_resSlice (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (r i h s:Fin 3) :
    C.resSlice (C.selector j) r i h s=C.Vbar (resSlot j) r i*C.Wbar (resSlot j) h s := by
  classical
  unfold Chart.resSlice
  simp_rw [selector_coeff C hT ha ha1 j]
  simp [ite_mul]

theorem selector_off_product (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (r i h s:Fin 3) (hri:r≠i) (hhs:h≠s) :
    C.Vbar (resSlot j) r i*C.Wbar (resSlot j) h s = rowSign C.P.a r i*colSign C.P.a s h*C.uvec j r*C.vvec j s := by
  rw [← selector_resSlice C hT ha ha1 j,residual_weighted_slice C hT ha ha1 _ _ _ _ _ hri hhs]
  change (1+C.P.a)⁻¹*Nmat C.P.a r s*rowSign C.P.a r i*colSign C.P.a s h*
      ((Bmat:Mat3 K)*C.testOf (C.product j)) r s=_
  rw [M_testOf]
  change (1+C.P.a)⁻¹*Nmat C.P.a r s*rowSign C.P.a r i*colSign C.P.a s h*
    ((1+C.P.a)*(Hmat C.P.a r s*(C.uvec j r*C.vvec j s)))=_
  calc
    _=((1+C.P.a)⁻¹*(1+C.P.a))*(Nmat C.P.a r s*Hmat C.P.a r s)*
      (rowSign C.P.a r i*colSign C.P.a s h*C.uvec j r*C.vvec j s):=by ring
    _=_:=by rw [inv_mul_cancel₀ ha1,Nmat_Hmat C.P.a ha]; ring

/-- Every residual held factor has the literal offdiagonal row/column
ratios, not just its selected first coordinates. -/
theorem Vbar_off_ratio (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (r i:Fin 3) (hri:r≠i) :
    C.Vbar (resSlot j) r i=rowSign C.P.a r i*C.uvec j r := by
  obtain ⟨s,hs⟩:=Function.ne_iff.mp (vvec_nonzero C (products_independent C hT ha ha1) j)
  have he:=selector_off_product C hT ha ha1 j r i (firstOther s) s hri (firstOther_ne s)
  change C.Vbar (resSlot j) r i*C.vvec j s=rowSign C.P.a r i*colSign C.P.a s (firstOther s)*C.uvec j r*C.vvec j s at he
  have hsign:colSign C.P.a s (firstOther s)=1:=by simp [colSign]
  rw [hsign,mul_one] at he
  exact mul_right_cancel₀ hs he

theorem Wbar_off_ratio (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h s:Fin 3) (hhs:h≠s) :
    C.Wbar (resSlot j) h s=colSign C.P.a s h*C.vvec j s := by
  obtain ⟨r,hr⟩:=Function.ne_iff.mp (uvec_nonzero C (products_independent C hT ha ha1) j)
  have he:=selector_off_product C hT ha ha1 j r (firstOther r) h s (Ne.symm (firstOther_ne r)) hhs
  change C.uvec j r*C.Wbar (resSlot j) h s=rowSign C.P.a r (firstOther r)*colSign C.P.a s h*C.uvec j r*C.vvec j s at he
  have hsign:rowSign C.P.a r (firstOther r)=1:=by simp [rowSign]
  rw [hsign,one_mul] at he
  apply mul_left_cancel₀ hr
  calc
    _ = _ := he
    _ = _ := by ring

#print axioms M_testOf
#print axioms weighted_testOf
#print axioms selected_weighted_identity
#print axioms products_span_top
#print axioms products_independent
#print axioms selector_coeff
#print axioms selector_resSlice
#print axioms selector_off_product
#print axioms Vbar_off_ratio
#print axioms Wbar_off_ratio
end M3Weighted233

/-! Canonical source body: Weighted233Lift -/

/-! Native diagonal lifts and all generic-a B/Csolo coefficient forms.
These are exact conditional chart identities, independent of the later
support-count and physical gauge arguments. -/
open scoped BigOperators Matrix
namespace M3Weighted233
open M3Foundation
universe u
variable {K:Type u} [Field K]
set_option linter.unusedSimpArgs false

def Params.f (C:Params K) (u:Vec3 K):Vec3 K:=
  ![-u 0+u 1/C.a-u 2,-u 0+u 1/C.a+C.d*u 2/C.a,(u 0+C.e*u 1+u 2)/C.a]
def Params.g (C:Params K) (v:Vec3 K):Vec3 K:=
  ![v 0-v 1+v 2/C.a,(-v 0+v 1+C.b*v 2)/C.a,v 0+(C.c*v 1+v 2)/C.a]
def Params.bSoloCol (C:Params K):Fin 3→Vec3 K:=![![-1,1,1],![1,-1,-C.b],![1,-C.c,-1]]

def Chart.z (C:Chart K) (j:Fin 9):Vec3 K:=fun i=>C.Vbar (resSlot j) i i
def Chart.w (C:Chart K) (j:Fin 9):Vec3 K:=fun h=>C.Wbar (resSlot j) h h
def Chart.Kmat (C:Chart K):Mat3 K:=fun i s=>C.Wbar (cSlot i) (firstOther s) s
def Chart.Kmirror (C:Chart K):Mat3 K:=fun h r=>C.Vbar (bSlot h) r (firstOther r)

def primaryNative (a:K) (u:Vec3 K):Vec3 K:=![-u 0,-u 1,-a⁻¹*u 2]
def primaryTri (a:K) (u:Vec3 K):Vec3 K:=![-(1+a)*a⁻¹*u 1,-(1+a)*u 0,(1+a)*a⁻¹*u 0]
def mirrorNative (a:K) (v:Vec3 K):Vec3 K:=![-a*v 0,-a⁻¹*v 1,-v 2]
def mirrorTri (a:K) (v:Vec3 K):Vec3 K:=![-(1+a)*v 1,-(1+a)*a⁻¹*v 0,(1+a)*v 0]
def Chart.Zform (C:Chart K) (u:Vec3 K):Vec3 K:=fun i=>
  primaryNative C.P.a u i-primaryTri C.P.a u i-(1+C.P.a)*sigma i*C.P.f u i*C.Kmat i i
def Chart.Wform (C:Chart K) (v:Vec3 K):Vec3 K:=fun h=>
  mirrorNative C.P.a v h-mirrorTri C.P.a v h-(1+C.P.a)*tau h*C.P.g v h*C.Kmirror h h

theorem selector_native_scaled (C:Chart K) (ha1:1+C.P.a≠0)
    (j:Fin 9) (r i h s:Fin 3) :
    Lmat C.P.a h i*((Bmat:Mat3 K)*C.selector j) r s=Lnum C.P.a h i*Hmat C.P.a r s*C.uvec j r*C.vvec j s := by
  change (1+C.P.a)⁻¹*Lnum C.P.a h i*((Bmat:Mat3 K)*C.testOf (C.product j)) r s=_
  rw [M_testOf]
  change (1+C.P.a)⁻¹*Lnum C.P.a h i*((1+C.P.a)*(Hmat C.P.a r s*(C.uvec j r*C.vvec j s)))=_
  calc
    _=((1+C.P.a)⁻¹*(1+C.P.a))*(Lnum C.P.a h i*Hmat C.P.a r s*C.uvec j r*C.vvec j s):=by ring
    _=_:=by rw [inv_mul_cancel₀ ha1,one_mul]

theorem tri_selector_alpha (C:Chart K) (j:Fin 9) (l:Fin 6) :
    C.tape.alpha (C.selector j) (triSlot l)=C.P.triScale l*(1+C.P.a)*
      Hmat C.P.a (C.P.triH l) (C.P.triI l)*C.uvec j (C.P.triH l)*C.vvec j (C.P.triI l) := by
  rw [tri_alpha]
  change C.P.triScale l*((Bmat:Mat3 K)*C.testOf (C.product j)) (C.P.triH l) (C.P.triI l)=_
  rw [M_testOf]
  change C.P.triScale l*((1+C.P.a)*(Hmat C.P.a (C.P.triH l) (C.P.triI l)*
      (C.uvec j (C.P.triH l)*C.vvec j (C.P.triI l))))=_
  ring

theorem b_alpha_general (C:Chart K) (A:Mat3 K) (h:Fin 3) :
    C.tape.alpha A (bSlot h)=dotProduct (((Bmat:Mat3 K)*A) h) (C.P.bSoloCol h) := by
  fin_cases h <;> simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Chart.tape,bSlot,
    Params.bSoloU,Params.bSoloCol,dyad,basisE,Bmat,dotProduct,Matrix.mul_apply,Matrix.vecMulVec_apply,
    Fin.sum_univ_three] <;> ring

theorem b_selector_alpha (C:Chart K) (j:Fin 9) (h:Fin 3) :
    C.tape.alpha (C.selector j) (bSlot h)=(1+C.P.a)*C.uvec j h*C.P.g (C.vvec j) h := by
  rw [b_alpha_general]
  change dotProduct (((Bmat:Mat3 K)*C.testOf (C.product j)) h) (C.P.bSoloCol h)=_
  rw [M_testOf]
  fin_cases h <;> simp [dotProduct,Chart.product,dyad,Matrix.vecMulVec_apply,Params.bSoloCol,
    Params.g,Chart.inverseWeightedMatrix,Hmat,div_eq_mul_inv,Fin.sum_univ_three] <;> ring

theorem c_selector_alpha (C:Chart K) (j:Fin 9) (i:Fin 3) :
    C.tape.alpha (C.selector j) (cSlot i)=(1+C.P.a)*C.vvec j i*C.P.f (C.uvec j) i := by
  fin_cases i <;> simp [MatrixTape.alpha,MatrixTape.gamma,MatrixTape.rotate,Chart.tape,cSlot,
    Params.cSoloU,Chart.selector,Chart.testOf,Chart.inverseWeightedMatrix,Chart.product,Binv,Hmat,Params.f,dyad,basisE,
    Matrix.mul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_three,div_eq_mul_inv] <;> ring

theorem cSlice_diag (C:Chart K) (j:Fin 9) (i h s:Fin 3) :
    C.cSlice (C.selector j) i i h s=(1+C.P.a)*C.vvec j i*C.P.f (C.uvec j) i*sigma i*C.Wbar (cSlot i) h s := by
  unfold Chart.cSlice
  simp_rw [c_selector_alpha,c_Vbar C]
  fin_cases i <;> simp [Fin.sum_univ_three,dyad,basisE,Matrix.vecMulVec_apply] <;> ring

theorem bSlice_diag (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 9) (r i h:Fin 3) :
    C.bSlice (C.selector j) r i h h=(1+C.P.a)*C.uvec j h*C.P.g (C.vvec j) h*tau h*C.Vbar (bSlot h) r i := by
  unfold Chart.bSlice
  simp_rw [b_selector_alpha,b_Wbar C ha1]
  fin_cases h <;> simp [Fin.sum_univ_three,dyad,basisE,Matrix.vecMulVec_apply] <;> ring

theorem triSlice_primary_off (C:Chart K) (ha1:1+C.P.a≠0) (A:Mat3 K) (i s:Fin 3) (his:i≠s) :
    C.triSlice A i i (firstOther s) s=0 := by
  unfold Chart.triSlice
  apply Finset.sum_eq_zero
  intro l hl
  rw [tri_Vbar,tri_Wbar_off C ha1 l (firstOther s) s (firstOther_ne s)]
  by_cases hi:i=C.P.triI l
  · have hs:s≠C.P.triI l:=fun he=>his (hi.trans he.symm)
    simp [hs]
  · simp [dyad,basisE,Matrix.vecMulVec_apply,hi]

theorem triSlice_mirror_off (C:Chart K) (ha1:1+C.P.a≠0) (A:Mat3 K) (h r:Fin 3) (hhr:h≠r) :
    C.triSlice A r (firstOther r) h h=0 := by
  unfold Chart.triSlice
  apply Finset.sum_eq_zero
  intro l hl
  rw [tri_Vbar_off C l r (firstOther r) (Ne.symm (firstOther_ne r)),tri_Wbar C ha1]
  by_cases hh:h=C.P.triH l
  · have hr:r≠C.P.triH l:=fun he=>hhr (hh.trans he.symm)
    simp [hr]
  · simp [dyad,basisE,Matrix.vecMulVec_apply,hh]

/-- The primary lift on a different physical column. -/
theorem primary_lift (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (i s:Fin 3) (his:i≠s) :
    (primaryDelta C.P.a i s*C.uvec j i-C.z j i)*C.vvec j s =
      (1+C.P.a)*sigma i*C.P.f (C.uvec j) i*C.vvec j i*C.Kmat i s := by
  have he:=split_native_slice C hT (C.selector j) i i (firstOther s) s
  rw [selector_resSlice C hT ha ha1,selector_native_scaled C ha1,
    triSlice_primary_off C ha1 _ i s his,bSlice_off C ha1 _ _ _ _ _ (firstOther_ne s),
    cSlice_diag C,primaryDelta_eq C.P.a ha i s (Ne.symm his),sub_zero,sub_zero] at he
  change C.z j i*C.vvec j s=primaryDelta C.P.a i s*C.uvec j i*C.vvec j s-
    (1+C.P.a)*C.vvec j i*C.P.f (C.uvec j) i*sigma i*C.Kmat i s at he
  linear_combination -he

/-- Mirror lift on a different physical row. -/
theorem mirror_lift (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (h r:Fin 3) (hhr:h≠r) :
    (mirrorDelta C.P.a h r*C.vvec j h-C.w j h)*C.uvec j r =
      (1+C.P.a)*tau h*C.P.g (C.vvec j) h*C.uvec j h*C.Kmirror h r := by
  have he:=split_native_slice C hT (C.selector j) r (firstOther r) h h
  rw [selector_resSlice C hT ha ha1,selector_native_scaled C ha1,
    triSlice_mirror_off C ha1 _ h r hhr,bSlice_diag C ha1,
    cSlice_off C _ _ _ _ _ (Ne.symm (firstOther_ne r)),sub_zero] at he
  simp only [sub_zero] at he
  change C.uvec j r*C.w j h=Lnum C.P.a h (firstOther r)*Hmat C.P.a r h*C.uvec j r*C.vvec j h-
    (1+C.P.a)*C.uvec j h*C.P.g (C.vvec j) h*tau h*C.Kmirror h r at he
  rw [mirrorDelta_eq C.P.a ha h r (Ne.symm hhr)] at he
  linear_combination -he

/-- The known triangles' contributions on the own diagonal lifts. -/
theorem triSlice_primary_own (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3) :
    C.triSlice (C.selector j) i i (firstOther i) i=primaryTri C.P.a (C.uvec j) i*C.vvec j i := by
  unfold Chart.triSlice
  simp_rw [tri_selector_alpha,tri_Vbar,tri_Wbar_off C ha1 _ (firstOther i) i (firstOther_ne i)]
  fin_cases i <;> simp [Fin.sum_univ_succ,Params.triH,Params.triI,Params.triScale,Params.triVColBar,
    triSign,firstOther,primaryTri,Hmat,dyad,basisE,Matrix.vecMulVec_apply] <;> ring

theorem triSlice_mirror_own (C:Chart K) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) :
    C.triSlice (C.selector j) h (firstOther h) h h=mirrorTri C.P.a (C.vvec j) h*C.uvec j h := by
  unfold Chart.triSlice
  simp_rw [tri_selector_alpha,tri_Vbar_off C _ h (firstOther h) (Ne.symm (firstOther_ne h)),tri_Wbar C ha1]
  fin_cases h <;> simp [Fin.sum_univ_succ,Params.triH,Params.triI,Params.triScale,Params.triWRow,
    triSign,firstOther,mirrorTri,Hmat,dyad,basisE,Matrix.vecMulVec_apply] <;> ring

theorem primary_native_own (C:Chart K) (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3) :
    Lmat C.P.a (firstOther i) i*((Bmat:Mat3 K)*C.selector j) i i=primaryNative C.P.a (C.uvec j) i*C.vvec j i := by
  rw [selector_native_scaled C ha1]
  fin_cases i <;> simp [Lnum,Hmat,primaryNative,firstOther,ha] <;> field_simp [ha] <;> ring

theorem mirror_native_own (C:Chart K) (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h:Fin 3) :
    Lmat C.P.a h (firstOther h)*((Bmat:Mat3 K)*C.selector j) h h=mirrorNative C.P.a (C.vvec j) h*C.uvec j h := by
  rw [selector_native_scaled C ha1]
  fin_cases h <;> simp [Lnum,Hmat,mirrorNative,firstOther,ha] <;> field_simp [ha] <;> ring

theorem primary_own_lift (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (i:Fin 3) (hv:C.vvec j i≠0) : C.z j i=C.Zform (C.uvec j) i := by
  have he:=split_native_slice C hT (C.selector j) i i (firstOther i) i
  rw [selector_resSlice C hT ha ha1,primary_native_own C ha ha1,triSlice_primary_own C ha1,
    bSlice_off C ha1 _ _ _ _ _ (firstOther_ne i),cSlice_diag C,sub_zero] at he
  change C.z j i*C.vvec j i=primaryNative C.P.a (C.uvec j) i*C.vvec j i-
    primaryTri C.P.a (C.uvec j) i*C.vvec j i-(1+C.P.a)*C.vvec j i*C.P.f (C.uvec j) i*sigma i*C.Kmat i i at he
  apply mul_right_cancel₀ hv
  rw [he]; unfold Chart.Zform; ring

theorem mirror_own_lift (C:Chart K) (hT:C.tape.BrentExact) (ha:C.P.a≠0) (ha1:1+C.P.a≠0)
    (j:Fin 9) (h:Fin 3) (hu:C.uvec j h≠0) : C.w j h=C.Wform (C.vvec j) h := by
  have he:=split_native_slice C hT (C.selector j) h (firstOther h) h h
  rw [selector_resSlice C hT ha ha1,mirror_native_own C ha ha1,triSlice_mirror_own C ha1,bSlice_diag C ha1,
    cSlice_off C _ _ _ _ _ (Ne.symm (firstOther_ne h)),sub_zero] at he
  change C.uvec j h*C.w j h=mirrorNative C.P.a (C.vvec j) h*C.uvec j h-
    mirrorTri C.P.a (C.vvec j) h*C.uvec j h-(1+C.P.a)*C.uvec j h*C.P.g (C.vvec j) h*tau h*C.Kmirror h h at he
  apply mul_left_cancel₀ hu
  rw [he]; unfold Chart.Wform; ring

#print axioms selector_native_scaled
#print axioms tri_selector_alpha
#print axioms b_selector_alpha
#print axioms c_selector_alpha
#print axioms primary_lift
#print axioms mirror_lift
#print axioms primary_own_lift
#print axioms mirror_own_lift
end M3Weighted233

/-! Canonical source body: Weighted233Patterns -/

/-! Exact zero-pattern implications of the distinct weighted lift
parameters. This stage uses only the chart and its native identities.
Subsequent capacity arguments must justify the geometrical pattern
eliminations separately. -/
namespace M3Weighted233
open M3Foundation
variable {K:Type*} [Field K]

def denseVec (u:Vec3 K):Prop:=∀i,u i≠0
def singletonVec (u:Vec3 K) (i:Fin 3):Prop:=u i≠0 ∧ ∀j,j≠i→u j=0
def missingVec (u:Vec3 K) (i:Fin 3):Prop:=u i=0 ∧ ∀j,j≠i→u j≠0
def Chart.dense (C:Chart K) (j:Fin 9):Prop:=denseVec (C.uvec j)∧denseVec (C.vvec j)
def Chart.uStar (C:Chart K) (j:Fin 9) (i:Fin 3):Prop:=singletonVec (C.uvec j) i∧denseVec (C.vvec j)
def Chart.vStar (C:Chart K) (j:Fin 9) (i:Fin 3):Prop:=denseVec (C.uvec j)∧singletonVec (C.vvec j) i
def Chart.matching (C:Chart K) (j:Fin 9) (i:Fin 3):Prop:=missingVec (C.uvec j) i∧missingVec (C.vvec j) i

theorem inv_add_one_ne (a:K) (ha:a≠0) (ha1:1+a≠0):a⁻¹+1≠0:=by
  intro hh
  apply ha1
  calc
    1+a=a*(a⁻¹+1):=by rw [mul_add,mul_inv_cancel₀ ha,mul_one]
    _=0:=by rw [hh,mul_zero]

theorem primary_delta_distinct (a:K) (ha:a≠0) (ha1:1+a≠0) (i:Fin 3):
    primaryDelta a i (firstOther i)≠primaryDelta a i (secondOther i):=by
  have hi:=inv_add_one_ne a ha ha1
  fin_cases i <;> simp [primaryDelta,firstOther,secondOther] <;> intro he
  · apply ha1; linear_combination he
  · apply hi; linear_combination he
  · apply hi; linear_combination he

theorem mirror_delta_distinct (a:K) (ha:a≠0) (ha1:1+a≠0) (i:Fin 3):
    mirrorDelta a i (firstOther i)≠mirrorDelta a i (secondOther i):=by
  have hi:=inv_add_one_ne a ha ha1
  fin_cases i <;> simp [mirrorDelta,firstOther,secondOther] <;> intro he
  · apply ha1; linear_combination he
  · apply hi; linear_combination he
  · apply hi; linear_combination he

/-- Two distinct delta equations with vanished RHS. -/
theorem two_delta_zero (d1 d2 u z:K) (hd:d1≠d2)
    (h1:d1*u-z=0) (h2:d2*u-z=0):u=0∧z=0:=by
  have he:(d1-d2)*u=0:=by linear_combination h1-h2
  have hu: u=0:=(mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hd)
  refine ⟨hu,?_⟩
  rw [hu,mul_zero,zero_sub,neg_eq_zero] at h1
  exact h1

theorem primary_missing (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hv:missingVec (C.vvec j) i): C.uvec j i=0∧C.z j i=0:=by
  have h1:=primary_lift C hT ha ha1 j i (firstOther i) (Ne.symm (firstOther_ne i))
  have h2:=primary_lift C hT ha ha1 j i (secondOther i) (Ne.symm (secondOther_ne i))
  rw [hv.1,mul_zero,zero_mul] at h1 h2
  exact two_delta_zero _ _ _ _ (primary_delta_distinct C.P.a ha ha1 i)
    ((mul_eq_zero.mp h1).resolve_right (hv.2 _ (firstOther_ne i)))
    ((mul_eq_zero.mp h2).resolve_right (hv.2 _ (secondOther_ne i)))

theorem mirror_missing (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hu:missingVec (C.uvec j) i): C.vvec j i=0∧C.w j i=0:=by
  have h1:=mirror_lift C hT ha ha1 j i (firstOther i) (Ne.symm (firstOther_ne i))
  have h2:=mirror_lift C hT ha ha1 j i (secondOther i) (Ne.symm (secondOther_ne i))
  rw [hu.1,mul_zero,zero_mul] at h1 h2
  exact two_delta_zero _ _ _ _ (mirror_delta_distinct C.P.a ha ha1 i)
    ((mul_eq_zero.mp h1).resolve_right (hu.2 _ (firstOther_ne i)))
    ((mul_eq_zero.mp h2).resolve_right (hu.2 _ (secondOther_ne i)))

theorem primary_row_nonempty (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hu:C.uvec j i≠0) (hv:∀s,s≠i→C.vvec j s≠0):
    ∃s,s≠i∧C.Kmat i s≠0:=by
  by_contra hn
  push_neg at hn
  have h1:=primary_lift C hT ha ha1 j i (firstOther i) (Ne.symm (firstOther_ne i))
  have h2:=primary_lift C hT ha ha1 j i (secondOther i) (Ne.symm (secondOther_ne i))
  rw [hn _ (firstOther_ne i),mul_zero] at h1
  rw [hn _ (secondOther_ne i),mul_zero] at h2
  exact hu (two_delta_zero _ _ _ _ (primary_delta_distinct C.P.a ha ha1 i)
    ((mul_eq_zero.mp h1).resolve_right (hv _ (firstOther_ne i)))
    ((mul_eq_zero.mp h2).resolve_right (hv _ (secondOther_ne i)))).1

theorem mirror_row_nonempty (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hv:C.vvec j i≠0) (hu:∀r,r≠i→C.uvec j r≠0):
    ∃r,r≠i∧C.Kmirror i r≠0:=by
  by_contra hn
  push_neg at hn
  have h1:=mirror_lift C hT ha ha1 j i (firstOther i) (Ne.symm (firstOther_ne i))
  have h2:=mirror_lift C hT ha ha1 j i (secondOther i) (Ne.symm (secondOther_ne i))
  rw [hn _ (firstOther_ne i),mul_zero] at h1
  rw [hn _ (secondOther_ne i),mul_zero] at h2
  exact hv (two_delta_zero _ _ _ _ (mirror_delta_distinct C.P.a ha ha1 i)
    ((mul_eq_zero.mp h1).resolve_right (hu _ (firstOther_ne i)))
    ((mul_eq_zero.mp h2).resolve_right (hu _ (secondOther_ne i)))).1

theorem sigma_ne_zero (i:Fin 3): (sigma i:K)≠0:=by fin_cases i <;> simp [sigma]
theorem tau_ne_zero (i:Fin 3): (tau i:K)≠0:=by fin_cases i <;> simp [tau]

theorem singleton_Bactive_row_zero (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hu:singletonVec (C.uvec j) i) (hg:C.P.g (C.vvec j) i≠0) :
    ∀r,r≠i→C.Kmirror i r=0:=by
  intro r hr
  have he:=mirror_lift C hT ha ha1 j i r hr.symm
  rw [hu.2 r hr,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 (tau_ne_zero i)) hg) hu.1)

theorem singleton_Cactive_row_zero (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i:Fin 3)
    (hv:singletonVec (C.vvec j) i) (hf:C.P.f (C.uvec j) i≠0) :
    ∀s,s≠i→C.Kmat i s=0:=by
  intro s hs
  have he:=primary_lift C hT ha ha1 j i s hs.symm
  rw [hv.2 s hs,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 (sigma_ne_zero i)) hf) hv.1)

theorem missing_primary_incoming (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (i s:Fin 3)
    (hi:i≠s) (hz:C.vvec j s=0) (hv:C.vvec j i≠0) (hK:C.Kmat i s≠0):
    C.P.f (C.uvec j) i=0:=by
  have he:=primary_lift C hT ha ha1 j i s hi
  rw [hz,mul_zero] at he
  rcases mul_eq_zero.mp he.symm with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ha1 (sigma_ne_zero i))
    · exact False.elim (hv h)
  · exact False.elim (hK h)

theorem missing_mirror_incoming (C:Chart K) (hT:C.tape.BrentExact)
    (ha:C.P.a≠0) (ha1:1+C.P.a≠0) (j:Fin 9) (h r:Fin 3)
    (hi:h≠r) (hz:C.uvec j r=0) (hu:C.uvec j h≠0) (hK:C.Kmirror h r≠0):
    C.P.g (C.vvec j) h=0:=by
  have he:=mirror_lift C hT ha ha1 j h r hi
  rw [hz,mul_zero] at he
  rcases mul_eq_zero.mp he.symm with h'|h'
  · rcases mul_eq_zero.mp h' with h'|h'
    · exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero ha1 (tau_ne_zero h))
    · exact False.elim (hu h')
  · exact False.elim (hK h')

#print axioms primary_delta_distinct
#print axioms mirror_delta_distinct
#print axioms primary_missing
#print axioms mirror_missing
#print axioms primary_row_nonempty
#print axioms mirror_row_nonempty
#print axioms singleton_Bactive_row_zero
#print axioms singleton_Cactive_row_zero
#print axioms missing_primary_incoming
#print axioms missing_mirror_incoming
end M3Weighted233
