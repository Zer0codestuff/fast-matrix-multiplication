import SevenCovered627
import DoublePlaneCodeSetup
/-! Exact mixed quartet relation. Every B* native product killed by
its physical row has the same unique literal W relation.
A zero coefficient in that relation forces the corresponding U
factor to lie in the native full rowbank. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter M3Weighted233
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem rowBank_of_annihilating_outer627 (T:Tape730 (K:=K)) (i:Fin 21) (b:Vec3 K) (hb:b≠0)
    (h:∀q p:Vec3 K,dotProduct b q=0→T.alpha (Matrix.vecMulVec q p) i=0):
    T.U i∈rowOnlyBank (K∙b):=by
  classical
  obtain ⟨k,hk⟩:=M3Pointcap.exists_nonzero_coord hb
  intro j
  refine Submodule.mem_span_singleton.mpr ⟨T.U i j k/b k,?_⟩
  funext l
  let q:Vec3 K:=b k•Pi.single l 1-b l•Pi.single k 1
  let p:Vec3 K:=Pi.single j 1
  have hq:dotProduct b q=0:=by
    change dotProduct b (b k•Pi.single l 1-b l•Pi.single k 1)=0
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single,dotProduct_single]
    simp [smul_eq_mul,mul_comm]
  have hh:=h q p hq
  rw [alpha_outer_eval] at hh
  have hrow:Matrix.vecMul p (T.U i)=T.U i j:=by
    funext a
    simp [p,Matrix.vecMul,dotProduct,Pi.single_apply]
  rw [hrow] at hh
  have he:b k*T.U i j l-b l*T.U i j k=0:=by
    change dotProduct (T.U i j) (b k•Pi.single l 1-b l•Pi.single k 1)=0 at hh
    rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_single,dotProduct_single] at hh
    simpa [smul_eq_mul] using hh
  change T.U i j k/b k*b l=T.U i j l
  apply (mul_right_cancel₀ hk)
  field_simp [hk]
  linear_combination -he

namespace SevenBase627
variable {S:Tape730 (K:=K)} {P:PlaneIncidence627 S} {D:FiveData627 P}
    {E:SixData627 D} (Q:SevenBase627 E)

theorem mixed_W_relation (h:S.BrentExact):
    ∃ c:{i // i∈P.I\P.Lmiss}→K,
      S.W Q.M.l=∑i,c i•S.W i.val ∧
      ∀i:{j // j∈P.I\P.Lmiss},S.alpha Q.test i.val=0→c i=0:=by
  classical
  let O:=P.I\P.Lmiss
  let f:=projectedWord730 S D.q Q.p D.j0
  obtain ⟨j,hj⟩:=Function.ne_iff.mp Q.hl
  obtain ⟨s,hs⟩:=Function.ne_iff.mp hj
  have hv:f Q.M.l j s≠0:=hs
  have hsum:=projectedWord730_sum_bank h D.q Q.p D.j0 P.Lmiss O
    Finset.disjoint_sdiff P.X D.hq (by rw [D.hVX];exact pointBank_outer730 _ _) Q.hs j s
  let l:{i // i∈P.Lmiss}:=⟨Q.M.l,Q.M.hl⟩
  have hOld:∑i:{a // a∈P.Lmiss},f i.val j s•S.W i.val=f Q.M.l j s•S.W Q.M.l:=by
    apply Finset.sum_eq_single l
    · intro i hi hne
      change projectedWord730 S D.q Q.p D.j0 i.val j s•S.W i.val=0
      rw [Q.hOld i.val i.property (fun he=>hne (Subtype.ext he)),Matrix.zero_apply,zero_smul]
    · simp
  change (∑i:{a // a∈P.Lmiss},f i.val j s•S.W i.val)+(∑i:{a // a∈O},f i.val j s•S.W i.val)=0 at hsum
  rw [hOld] at hsum
  let v:=f Q.M.l j s
  let c: {i // i∈O}→K:=fun i=>-(f i.val j s)/v
  refine ⟨c,?_,?_⟩
  · have hh:S.W Q.M.l=-(v⁻¹•(∑i:{a // a∈O},f i.val j s•S.W i.val)):=by
      have he:=eq_neg_of_add_eq_zero_left hsum
      calc
        S.W Q.M.l =v⁻¹•(v•S.W Q.M.l):=by rw [smul_smul,inv_mul_cancel₀ hv,one_smul]
        _=v⁻¹• (-(∑i:{a // a∈O},f i.val j s•S.W i.val)):=congrArg (fun M=>v⁻¹•M) he
        _=_:=smul_neg _ _
    rw [hh,Finset.smul_sum,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul,←neg_smul]
    congr 1
    simp [c,div_eq_mul_inv,mul_comm]
  · intro i hi
    change -(f i.val j s)/v=0
    simp [f,projectedWord730_apply,show S.alpha (Matrix.vecMulVec D.q Q.p) i.val=0 from hi]

theorem pure_U_of_selector_zero (h:S.BrentExact) (i:Fin 21)
    (hi:i∈P.I\P.Lmiss) (hα:S.alpha Q.test i=0):
    S.U i∈rowOnlyBank (K∙Q.M.b):=by
  classical
  let O:=P.I\P.Lmiss
  let B:=Matrix.vecMulVec Q.M.t Q.M.b
  let β:=S.beta B
  obtain ⟨c,hc,hcz⟩:=Q.mixed_W_relation h
  have hβ:β i≠0:=by
    have hm:i∈activeSlice S.rotate.rotate B:=by rw [Q.M.hsupport];exact Finset.mem_insert_of_mem hi
    simpa [β,B,activeSlice,MatrixTape.beta] using hm
  apply rowBank_of_annihilating_outer627 S i Q.M.b Q.M.hb
  intro q p horth
  let A:=Matrix.vecMulVec q p
  let a:=S.alpha A
  have he:=h.mul_eq A B
  have hz:B*A=0:=by rw [show B=Matrix.vecMulVec Q.M.t Q.M.b from rfl,show A=Matrix.vecMulVec q p from rfl,Matrix.vecMulVec_mul_vecMulVec,horth,zero_smul,Matrix.vecMulVec_zero]
  rw [hz] at he
  have hs:∑j,(a j*β j)•S.W j=(∑j∈insert Q.M.l O,(a j*β j)•S.W j):=by
    symm;apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj hn
    have hβ0:β j=0:=by
      by_contra hb
      exact hn (Q.M.hsupport ▸ (by simpa [β,B,activeSlice,MatrixTape.beta] using hb))
    rw [hβ0,mul_zero,zero_smul]
  change ∑j,(a j*β j)•S.W j=0 at he
  rw [hs,Finset.sum_insert (fun hm=>(Finset.mem_sdiff.mp hm).2 Q.M.hl),hc,Finset.smul_sum] at he
  rw [Finset.sum_subtype O (fun _=>Iff.rfl)] at he
  change (∑j:{k // k∈O},(a Q.M.l*β Q.M.l)•(c j•S.W j.val))+(∑j:{k // k∈O},(a j.val*β j.val)•S.W j.val)=0 at he
  simp_rw [smul_smul] at he
  rw [←Finset.sum_add_distrib] at he
  simp_rw [←add_smul] at he
  let ii:{j // j∈O}:=⟨i,hi⟩
  have hcoef:=Fintype.linearIndependent_iff.mp Q.M.hWli _ he ii
  have hz':c ii=0:=hcz ii hα
  change (a Q.M.l*β Q.M.l)*c ii+a i*β i=0 at hcoef
  rw [hz',mul_zero,zero_add] at hcoef
  exact (mul_eq_zero.mp hcoef).resolve_right hβ

end SevenBase627
#print axioms rowBank_of_annihilating_outer627
#print axioms SevenBase627.mixed_W_relation
#print axioms SevenBase627.pure_U_of_selector_zero
end M3Low627
