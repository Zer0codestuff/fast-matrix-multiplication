import YangQuotient
/-! Explicit physical Yang dimension argument with a normalized rank-one
test and a second row direction. -/
open scoped BigOperators Matrix
namespace M3Native
open M3Foundation M3Conductor
variable {K P Q S I : Type*} [Field K] [IsAlgClosed K]
variable [Fintype P] [Fintype Q] [Fintype S] [Fintype I]

def testWord (T : MatrixTape K P Q S I) (G : Finset I) (C : Matrix P S K) : G→K :=
  fun i => T.gamma C i

theorem native_bank_mul {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (G : Finset I) (C : Matrix P S K) (B : Matrix S Q K)
    (hz : ∀ i∉G,T.gamma C i=0) :
    bankMap (K := K) (fun i : G => T.U i) (testWord T G C * betaRestrict T G B) = C*B := by
  change (∑ i : G,(T.gamma C i * T.beta B i) • T.U i)=_
  calc
    _=∑ i∈G,(T.beta B i*T.gamma C i) • T.U i := by
      rw [(Finset.sum_subtype G (fun _ => Iff.rfl)
        (fun i : I => (T.beta B i*T.gamma C i) • T.U i))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_comm]
    _=C*B := native_mul_sum_support h C B G hz

theorem yang_rank14_normalized
    {T : MatrixTape K P Q S I} (h : T.BrentExact)
    (hp : Fintype.card P=3) (hq : Fintype.card Q=3) (hs : Fintype.card S=2)
    (G : Finset I) (E : Submodule K (Matrix P S K)) (hE : supported T G E)
    (hcol : Module.finrank K (colAggregate E)=3)
    (hrow : Module.finrank K (rowAggregate E)=2)
    (a0 a1 b bp : P→K) (p q x y : S→K)
    (hba0 : dotProduct bp a0=0) (hba1 : dotProduct bp a1=1)
    (hpx : dotProduct p x=1) (hpy : dotProduct p y=0)
    (hqx : dotProduct q x=0) (hqy : dotProduct q y=1)
    (hC0 : Matrix.vecMulVec a0 p∈E)
    (hC1 : Matrix.vecMulVec a1 p∈E)
    (hC2 : Matrix.vecMulVec a0 q+Matrix.vecMulVec b p∈E)
    (hnz : ∀ i∈G,T.gamma (Matrix.vecMulVec a0 p) i≠0) :
    14≤G.card := by
  classical
  let U := (rowApply (Q := Q) p).ker
  let W := bankMap (K := K) (fun i : G => T.U i)
  let L := W.ker
  let β := betaRestrict T G
  let C0 := Matrix.vecMulVec a0 p
  let C1 := Matrix.vecMulVec a1 p
  let C2 := Matrix.vecMulVec a0 q+Matrix.vecMulVec b p
  let d0 := testWord T G C0
  let d1 := testWord T G C1
  let d2 := testWord T G C2
  let Z := mulLeftLin (Q := Q) (Matrix.vecMulVec x q)
  have hWrange : Module.finrank K W.range=9 := by
    have hlow := col_mass_to_U h G E hE
    have hmax := Submodule.finrank_le W.range
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,hp,hq] at hmax
    rw [hq,hcol] at hlow
    have hh : W.range=activeU T G := bankMap_range _
    rw [← hh] at hlow
    omega
  have hLdim : Module.finrank K L+9=G.card := by
    have hh := LinearMap.finrank_range_add_finrank_ker W
    rw [hWrange,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hh
    change 9+Module.finrank K L=G.card at hh
    omega
  have hβrank : Module.finrank K β.range=6 := by
    have hlow := row_mass_to_V h G E hE
    have hh := betaRestrict_finrank T G
    change Module.finrank K β.range=Module.finrank K (activeV T G) at hh
    rw [← hh,hq,hrow] at hlow
    have hmax := LinearMap.finrank_range_le β
    rw [Module.finrank_matrix,Module.finrank_self,mul_one,hs,hq] at hmax
    omega
  have hβinj : Function.Injective β := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have hh := LinearMap.finrank_range_add_finrank_ker β
    rw [hβrank,Module.finrank_matrix,Module.finrank_self,mul_one,hs,hq] at hh
    omega
  have hUr : Function.Surjective (rowApply (Q := Q) p) := by
    intro r
    exact ⟨Matrix.vecMulVec x r,by rw [rowApply_outer,hpx,one_smul]⟩
  have hUdim : Module.finrank K U=3 := by
    have hh := LinearMap.finrank_range_add_finrank_ker (rowApply (Q := Q) p)
    rw [LinearMap.range_eq_top.mpr hUr,finrank_top,Module.finrank_fintype_fun_eq_card,
      Module.finrank_matrix,Module.finrank_self,mul_one,hs,hq] at hh
    change 3+Module.finrank K U=2*3 at hh
    omega
  have act0 (B : Matrix S Q K) : W (d0*β B)=C0*B :=
    native_bank_mul h G C0 B (hE C0 hC0)
  have act1 (B : Matrix S Q K) : W (d1*β B)=C1*B :=
    native_bank_mul h G C1 B (hE C1 hC1)
  have act2 (B : Matrix S Q K) : W (d2*β B)=C2*B :=
    native_bank_mul h G C2 B (hE C2 hC2)
  let f0 := (diagMul d0).comp (β.comp U.subtype)
  let f1 := (diagMul d1).comp (β.comp U.subtype)
  let f2 := (diagMul d2).comp (β.comp U.subtype) -
      (diagMul d0).comp (β.comp (Z.comp U.subtype))
  have hf0 (u : U) : f0 u∈L := by
    apply LinearMap.mem_ker.mpr
    change W (d0*β u.val)=0
    rw [act0,show C0=Matrix.vecMulVec a0 p from rfl,Matrix.vecMulVec_mul]
    have hu : Matrix.vecMul p u.val=0 := u.property
    rw [hu,Matrix.vecMulVec_zero]
  have hf1 (u : U) : f1 u∈L := by
    apply LinearMap.mem_ker.mpr
    change W (d1*β u.val)=0
    rw [act1,show C1=Matrix.vecMulVec a1 p from rfl,Matrix.vecMulVec_mul]
    have hu : Matrix.vecMul p u.val=0 := u.property
    rw [hu,Matrix.vecMulVec_zero]
  have hC0Z (B : Matrix S Q K) : C0*(Z B)=Matrix.vecMulVec a0 (Matrix.vecMul q B) := by
    change Matrix.vecMulVec a0 p*(Matrix.vecMulVec x q*B)=_
    rw [← Matrix.mul_assoc,Matrix.vecMulVec_mul_vecMulVec,hpx,one_smul,Matrix.vecMulVec_mul]
  have hf2 (u : U) : f2 u∈L := by
    apply LinearMap.mem_ker.mpr
    change W (d2*β u.val-d0*β (Z u.val))=0
    rw [map_sub,act2,act0,hC0Z,show C2=Matrix.vecMulVec a0 q+Matrix.vecMulVec b p from rfl,
      Matrix.add_mul,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul]
    have hu : Matrix.vecMul p u.val=0 := u.property
    rw [hu,Matrix.vecMulVec_zero,add_zero,sub_self]
  have hinj : Function.Injective f0 := by
    intro u v he
    apply Subtype.ext
    apply hβinj
    funext i
    have hh : d0 i*β u.val i=d0 i*β v.val i := congrFun he i
    exact mul_left_cancel₀ (hnz i i.property) hh
  have hjoint (u : U) (h1 : f1 u∈f0.range) (h2 : f2 u∈f0.range) : u=0 := by
    obtain ⟨u1,h1⟩ := h1
    obtain ⟨u2,h2⟩ := h2
    change d0*β u1.val=d1*β u.val at h1
    change d0*β u2.val=d2*β u.val-d0*β (Z u.val) at h2
    have he : d2*β u1.val=d1*β (Z u.val)+d1*β u2.val := by
      funext i
      have hh1 := congrFun h1 i
      have hh2 := congrFun h2 i
      change d0 i*β u1.val i=d1 i*β u.val i at hh1
      change d0 i*β u2.val i=d2 i*β u.val i-d0 i*β (Z u.val) i at hh2
      change d2 i*β u1.val i=d1 i*β (Z u.val) i+d1 i*β u2.val i
      apply mul_left_cancel₀ (show d0 i≠0 from hnz i i.property)
      linear_combination d2 i*hh1-d1 i*hh2
    have hh := congrArg W he
    rw [map_add,act2,act1,act1] at hh
    have hC1Z : C1*(Z u.val)=Matrix.vecMulVec a1 (Matrix.vecMul q u.val) := by
      change Matrix.vecMulVec a1 p*(Matrix.vecMulVec x q*u.val)=_
      rw [← Matrix.mul_assoc,Matrix.vecMulVec_mul_vecMulVec,hpx,one_smul,Matrix.vecMulVec_mul]
    have hpu : rowApply p u.val=0 := u.property
    have hpu1 : Matrix.vecMul p u1.val=0 := u1.property
    have hpu2 : Matrix.vecMul p u2.val=0 := u2.property
    rw [hC1Z,show C2=Matrix.vecMulVec a0 q+Matrix.vecMulVec b p from rfl,
      show C1=Matrix.vecMulVec a1 p from rfl,Matrix.add_mul,
      Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul,hpu1,hpu2,
      Matrix.vecMulVec_zero,Matrix.vecMulVec_zero,add_zero,add_zero] at hh
    have hq0 := congrArg (rowApply bp) hh
    rw [rowApply_outer,rowApply_outer,hba0,hba1,zero_smul,one_smul] at hq0
    have hqU : rowApply q u.val=0 := hq0.symm
    have hpair : Function.Injective (rowApplyPair (Q := Q) p q) := by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [Module.finrank_matrix,Module.finrank_self,mul_one,Module.finrank_prod,
          Module.finrank_fintype_fun_eq_card,hs,hq])).mpr
      exact rowApplyPair_surjective p q x y hpx hpy hqx hqy
    apply Subtype.ext
    apply hpair
    change rowApplyPair p q u.val=rowApplyPair p q (0 : Matrix S Q K)
    rw [map_zero]
    exact Prod.ext hpu hqU
  have hY := yang_quotient_dim L f0 f1 f2 hf0 hf1 hf2 hinj hjoint
  omega

#print axioms native_bank_mul
#print axioms yang_rank14_normalized
end M3Native
