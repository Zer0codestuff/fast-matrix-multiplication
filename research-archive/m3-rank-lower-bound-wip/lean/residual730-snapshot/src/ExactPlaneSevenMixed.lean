import MixedStationPencil
import ExactPlaneSeven
/-! An exact-seven row plane and missed actual B station produce the exact
mixed quartet. This endpoint construction does not use a coordinate chart. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K I : Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]

structure MixedSeven (T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I)
    (I₀ L:Finset I) (r t0 b0:Fin 3→K) where
  t : Fin 3→K
  b : Fin 3→K
  ht : t≠0
  hb : b≠0
  htline : K∙t≠K∙t0
  hbline : K∙b≠K∙b0
  l : I
  hl : l∈L
  hsupport : activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=insert l (I₀\L)
  h4 : (I₀\L).card=4
  htplane : dotProduct r t=0
  hWspan : activeU T.rotate.rotate (I₀\L)=pointBank t⊔K∙T.W l
  hUspan : activeU T.rotate.rotate.reverse.rotate (I₀\L)=pointBank b⊔K∙(T.U l).transpose
  hWli : LinearIndependent K (fun i:{j // j∈I₀\L}=>T.W i.val)
  hUli : LinearIndependent K (fun i:{j // j∈I₀\L}=>(T.U i.val).transpose)

theorem exact_plane7_mixed730
    {T:MatrixTape K (Fin 3) (Fin 3) (Fin 3) I} (h:T.BrentExact) (hI:Fintype.card I≤21)
    (a r t0 b0:Fin 3→K) (ha:a≠0) (hr:r≠0) (ht0:t0≠0) (hb0:b0≠0)
    (h3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (I₀ L:Finset I) (h7:I₀.card=7)
    (hI₀:∀ i∈I₀,wRow T r i=0)
    (hn:∀ i∈Finset.univ\I₀,wRow T r i≠0)
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t0 b0)=L)
    (hL3:L.card=3) (hLin:L⊆I₀) (hmiss:dotProduct r t0=0)
    (hOnly:∀ H⊆I₀,CAtom T.rotate.rotate H→H=L) :
    Nonempty (MixedSeven T I₀ L r t0 b0):=by
  classical
  let E:=planeBFamily T r I₀
  have hE2:Module.finrank K E=2:=exact_seven_B_family h hI a r ha hr h3 I₀ h7 hI₀ hn
  have hE:supported T.rotate.rotate I₀ E:=by
    intro B hB i hi
    exact (planeBFamily_membership T r I₀ B).mp hB |>.2 i hi
  have hB0:Matrix.vecMulVec t0 b0∈E:=by
    apply (planeBFamily_membership T r I₀ _).mpr
    constructor
    · rw [leftApply_eq_vecMul,Matrix.vecMul_vecMulVec,hmiss,zero_smul]
    · intro i hi
      have hh:i∉L:=fun hLmem=>hi (hLin hLmem)
      rw [← hL] at hh
      simpa [activeSlice,MatrixTape.beta] using hh
  have hh:=mixed_station_pencil730 h.rotate.rotate hI I₀ h7.le E hE hE2 t0 b0 ht0 hb0 hB0
    (by rwa [hL]) (by intro H hH hA; rw [hL]; exact hOnly H hH hA)
  let F : Finset I→Prop:=fun L' =>
    ∃ t b:Fin 3→K,∃ l:I,t≠0∧b≠0∧K∙t≠K∙t0∧K∙b≠K∙b0∧
      Matrix.vecMulVec t b∈E∧
      (activeSlice T.rotate.rotate (Matrix.vecMulVec t b))∩L'={l}∧
      (activeSlice T.rotate.rotate (Matrix.vecMulVec t b))\L'=I₀\L'∧
      (I₀\L').card=4∧
      activeU T.rotate.rotate (I₀\L')=pointBank t⊔K∙T.W l∧
      activeU T.rotate.rotate.reverse.rotate (I₀\L')=pointBank b⊔K∙(T.U l).transpose∧
      LinearIndependent K (fun i:{j // j∈I₀\L'}=>T.W i.val)∧
      LinearIndependent K (fun i:{j // j∈I₀\L'}=>(T.U i.val).transpose)
  have he:F (activeSlice T.rotate.rotate (Matrix.vecMulVec t0 b0)):=hh
  have he':F L:=hL ▸ he
  obtain ⟨t,b,l,ht,hb,htline,hbline,hB,hl,ho,h4,hWspan,hUspan,hWli,hUli⟩:=he'
  have hlL:l∈L:=by
    have hh:l∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)∩L:=by rw [hl]; simp
    exact (Finset.mem_inter.mp hh).2
  have hsup:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=insert l (I₀\L):=by
    ext i
    by_cases hm:i∈L
    · have hnot:i∉I₀\L:=by simp [hm]
      have hiff:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)↔i∈(activeSlice T.rotate.rotate (Matrix.vecMulVec t b))∩L:=by simp [hm]
      rw [hiff,hl]
      simp [hnot]
    · have hiff:i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)↔i∈(activeSlice T.rotate.rotate (Matrix.vecMulVec t b))\L:=by simp [hm]
      have hne:i≠l:=fun he=>hm (he.symm ▸ hlL)
      rw [hiff,ho]
      simp [hne]
  have hleft:Matrix.vecMul r (Matrix.vecMulVec t b)=0:=by
    simpa [leftApply_eq_vecMul] using ((planeBFamily_membership T r I₀ _).mp hB).1
  rw [Matrix.vecMul_vecMulVec] at hleft
  have hplane:dotProduct r t=0:=(smul_eq_zero.mp hleft).resolve_right hb
  exact ⟨⟨t,b,ht,hb,htline,hbline,l,hlL,hsup,h4,hplane,hWspan,hUspan,hWli,hUli⟩⟩

#print axioms exact_plane7_mixed730
end M3Low223
