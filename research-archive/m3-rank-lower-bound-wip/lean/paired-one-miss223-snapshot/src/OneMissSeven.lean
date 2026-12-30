import MixedStationPencil
import ExactPlaneSeven
import TwinSandwich

/-! Exact seven-label plane: invoke the verified general mixed
station pencil, then use the two actual A-row tails. -/
open scoped Matrix BigOperators
namespace M3OneMiss
open M3Foundation M3Conductor M3Native M3Atoms M3PlaneFilter M3Twin M3Low223
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I
local notation "M" => Matrix (Fin 3) (Fin 3) K

theorem point_column_vecMul_zero (a s:Fin 3→K) (W:M)
    (hW:W∈pointBank a) (hs:dotProduct s a=0) :
    Matrix.vecMul s W=0 := by
  obtain ⟨v,rfl⟩:=pointBank_outer_exists a W hW
  rw [Matrix.vecMul_vecMulVec,hs,zero_smul]

theorem two_family_members_one_line_impossible
    {X:Type*} [AddCommGroup X] [Module K X]
    (x y m:X) (hli:LinearIndependent K (![x,y] : Fin 2→X))
    (hx:x∈K∙m) (hy:y∈K∙m):False := by
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hx
  obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp hy
  have hn:y≠0:=by exact (linearIndependent_fin2.mp hli).1
  have hd0:d≠0:=by intro hz;apply hn;rw [←hd,hz,zero_smul]
  apply (linearIndependent_fin2.mp hli).2 (c/d)
  change (c/d) • y=x
  rw [←hd,smul_smul,div_mul_cancel₀ _ hd0,hc]

/-- Mixed old label lies in the same rowbank as the two independent
outside labels which belong to one old A station. -/
theorem mixed_row_forced_by_two
    (T:Tape) (H:Finset I) (l e f:I)
    (he:e∈H) (hf:f∈H) (hne:e≠f)
    (t0 t1 p:Fin 3→K) (ht0:t0≠0) (ht1:t1≠0)
    (hLine:K∙t0≠K∙t1)
    (hWl:T.W l∈pointBank t0)
    (hWe:(T.W e).transpose∈pointBank p) (hWf:(T.W f).transpose∈pointBank p)
    (hSpan:activeU T.rotate.rotate H=pointBank t1⊔K∙T.W l)
    (hli:LinearIndependent K (fun i:{j // j∈H}=>T.W i.val)):
    (T.W l).transpose∈pointBank p := by
  classical
  obtain ⟨v,hv⟩:=pointBank_outer_exists t0 (T.W l) hWl
  have hPair:=independent_of_distinct_lines ht0 ht1 hLine
  obtain ⟨s,s',hs0,hs1,_,_⟩:=dual_pair t0 t1 hPair
  by_contra hn
  have hvnot:v∉K∙p:=by
    intro hm
    apply hn
    rw [hv,Matrix.transpose_vecMulVec]
    intro j
    have hh:=Submodule.smul_mem (K∙p) (t0 j) hm
    convert hh using 1
    funext k
    simp [Matrix.vecMulVec_apply,mul_comm]
  have hForce (i:I) (hi:i∈H) (hrow:(T.W i).transpose∈pointBank p):
      T.W i∈pointBank t1 := by
    have hm:T.W i∈pointBank t1⊔K∙T.W l:=hSpan ▸ activeU_mem T.rotate.rotate H i hi
    obtain ⟨A,hA,B,hB,hAB⟩:=Submodule.mem_sup.mp hm
    obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hB
    have heq:T.W i=A+c•T.W l:=by rw [hc];exact hAB.symm
    have hproj:Matrix.vecMul s (T.W i)=c•v:=by
      rw [heq,Matrix.vecMul_add,Matrix.vecMul_smul,point_column_vecMul_zero t1 s A hA hs1,
        hv,Matrix.vecMul_vecMulVec,hs0,one_smul,zero_add]
    have hmem:Matrix.vecMul s (T.W i)∈K∙p:=point_row_vecMul_mem p s (T.W i) hrow
    have hc0:c=0:=by
      by_contra h0
      apply hvnot
      rw [hproj] at hmem
      exact (Submodule.smul_mem_iff _ h0).mp hmem
    rwa [heq,hc0,zero_smul,add_zero]
  have h1:=in_two_pointBanks t1 p ht1 (T.W e) (hForce e he hWe) hWe
  have h2:=in_two_pointBanks t1 p ht1 (T.W f) (hForce f hf hWf) hWf
  let j:Fin 2→{i // i∈H}:=![⟨e,he⟩,⟨f,hf⟩]
  have hj:Function.Injective j:=by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [j,Subtype.ext_iff]
  have hli':LinearIndependent K (![T.W e,T.W f]:Fin 2→M):=by
    have he:=hli.comp j hj
    convert he using 1
    funext a
    fin_cases a <;> rfl
  exact two_family_members_one_line_impossible (T.W e) (T.W f) (Matrix.vecMulVec t1 p) hli' h1 h2

theorem one_miss_exact7
    {T:Tape} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (r a:Fin 3→K) (hr:r≠0) (ha:a≠0)
    (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (t b:Fin 3→K) (ht:t≠0) (hb:b≠0) (horth:dotProduct r t=0)
    (I₀ G F:Finset I) (h7:I₀.card=7) (hplane:∀ i∈I₀,wRow T r i=0)
    (hn:∀ i∈Finset.univ\I₀,wRow T r i≠0)
    (hG:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=G) (hG3:G.card=3) (hsub:G⊆I₀)
    (hOnly:∀ H⊆I₀,CAtom T.rotate.rotate H→H=G)
    (p:Fin 3→K) (hp:p≠0) (hF3:F.card=3) (hGF:Disjoint G F)
    (hF:∀i∈F,(T.W i).transpose∈pointBank p)
    (e f:I) (hef:e≠f) (he:e∈I₀\G) (hf:f∈I₀\G) (heF:e∈F) (hfF:f∈F):False := by
  classical
  let E:=planeBFamily T r I₀
  have hE2:Module.finrank K E=2:=exact_seven_B_family h hI a r ha hr hC3 I₀ h7 hplane hn
  have hE:supported T.rotate.rotate I₀ E:=by
    intro B hB i hi
    exact (planeBFamily_membership T r I₀ B).mp hB |>.2 i hi
  have hB0:Matrix.vecMulVec t b∈E:=by
    apply (planeBFamily_membership T r I₀ _).mpr
    constructor
    · rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,horth,zero_smul]
    · intro i hi
      have hh:i∉G:=fun hm=>hi (hsub hm)
      rw [←hG] at hh
      simpa [activeSlice,MatrixTape.beta] using hh
  have hh:=mixed_station_pencil730 h.rotate.rotate hI I₀ (by omega) E hE hE2 t b ht hb hB0
    (by rwa [hG]) (by intro H hH hA; rw [hG];exact hOnly H hH hA)
  dsimp only at hh
  obtain ⟨t1,b1,l,ht1,hb1,hLt,hLb,hBe,hInter,hOut,h4,hSpan,hSpanV,hLI,hLIV⟩:=hh
  have hInter':(activeSlice T.rotate.rotate (Matrix.vecMulVec t1 b1))∩G={l}:=hG ▸ hInter
  have hSpan':activeU T.rotate.rotate (I₀\G)=pointBank t1⊔K∙T.W l:=hG ▸ hSpan
  have hLI':LinearIndependent K (fun i:{j // j∈I₀\G}=>T.W i.val):=hG ▸ hLI
  have hl:l∈G:=by
    have hmem:l∈activeSlice T.rotate.rotate (Matrix.vecMulVec t1 b1)∩G:=by rw [hInter'];simp
    exact (Finset.mem_inter.mp hmem).2
  have hWl:T.W l∈pointBank t:=by
    rw [←rankOne_support3_bank h.rotate.rotate t b ht hb (by simp) (by rwa [hG])]
    exact activeU_mem T.rotate.rotate _ l (by rwa [hG])
  have hrow:=mixed_row_forced_by_two T (I₀\G) l e f he hf hef t t1 p ht ht1 hLt.symm
    hWl (hF e heF) (hF f hfF) hSpan' hLI'
  have hlNot:l∉F:=fun hm=>Finset.disjoint_left.mp hGF hl hm
  have hcap:=exact_point_capacity3 h.rotate.reverse.rotate hI p hp (insert l F)
    (by intro i hi;rcases Finset.mem_insert.mp hi with rfl|hi;exact hrow;exact hF i hi)
  rw [Finset.card_insert_of_notMem hlNot,hF3] at hcap
  omega

#print axioms point_column_vecMul_zero
#print axioms two_family_members_one_line_impossible
#print axioms mixed_row_forced_by_two
#print axioms one_miss_exact7
end M3OneMiss
