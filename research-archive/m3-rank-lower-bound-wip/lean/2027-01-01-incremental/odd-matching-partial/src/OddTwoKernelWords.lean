import CriticalPred

/-! A direct two-kernel-word argument. No critical-chain decomposition
is needed: one word in c₁ B is killed, and one nonzero B word is
supported on c₁-zero coordinates. The second multiplier's image is
a line. On the active c₁ coordinates, subtracting a suitable isolated
word produces the ratio-times-original killed word. Two independent
kernel words force exact coordinate coloops. -/
open scoped BigOperators
namespace M3Odd222
open M3CriticalFive
variable {K X M:Type*} [Field K] [Fintype X] [AddCommGroup M] [Module K M]

theorem two_kernel_words_coordinate_zero666
    (f:(X→K)→ₗ[K]M) (hker:Module.finrank K f.ker=2)
    (g h:X→K) (hg:g∈f.ker) (hh:h∈f.ker) (hg0:g≠0)
    (hne:∀c:K,c•g≠h) (i:X) (hgi:g i=0) (hhi:h i=0):
    ∀z∈f.ker,z i=0:=by
  let L:=Submodule.span K (Set.range (![h,g]:Fin 2→(X→K)))
  have hhi0:h≠0:=fun he=>hne 0 (by rw [zero_smul,he])
  have hli:LinearIndependent K (![h,g]:Fin 2→(X→K)):=by
    apply linearIndependent_fin2.mpr
    exact ⟨by simpa using hg0,fun c hc=>hne c (by simpa using hc)⟩
  have hsub:L≤f.ker:=Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩;fin_cases j <;> assumption)
  have hL:Module.finrank K L=2:=by
    rw [show L=Submodule.span K (Set.range (![h,g]:Fin 2→(X→K))) from rfl,finrank_span_eq_card hli,Fintype.card_fin]
  have he:L=f.ker:=Submodule.eq_of_le_of_finrank_le hsub (by omega)
  rw [←he]
  intro z hz
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hz
  rw [←hc]
  simp [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,hgi,hhi]

set_option maxHeartbeats 600000 in
theorem two_multiplier_killed_ratio_colooops666
    (f:(X→K)→ₗ[K]M) (hker:Module.finrank K f.ker=2)
    (B:Submodule K (X→K)) (c₀ c₁ g w l:X→K)
    (hw:w∈B) (hl:l∈B)
    (hg:c₁*w=g) (hgz:g∈f.ker) (hg0:g≠0)
    (hlzero:∀i,c₁ i≠0→l i=0)
    (hl0:c₀*l≠0)
    (himage:Module.finrank K ((B.map (M3CriticalFive.diagMul c₀)).map f)≤1)
    (a b:X) (ha:c₁ a≠0) (hb:c₁ b≠0) (hga:g a≠0) (hgb:g b≠0)
    (hRatio:c₀ a/c₁ a≠c₀ b/c₁ b):
    ∀i,c₁ i≠0→g i=0→∀v∈f.ker,v i=0:=by
  classical
  let L:=(B.map (M3CriticalFive.diagMul c₀)).map f
  let u:=c₀*l
  let v:=c₀*w
  have huL:f u∈L:=⟨u,⟨l,hl,rfl⟩,rfl⟩
  have hvL:f v∈L:=⟨v,⟨w,hw,rfl⟩,rfl⟩
  by_cases hu:f u=0
  · have huK:u∈f.ker:=LinearMap.mem_ker.mpr hu
    have huNZ:u≠0:=hl0
    have hne:∀d:K,d•g≠u:=by
      intro d he
      have hh:=congrFun he a
      change d*g a=c₀ a*l a at hh
      rw [hlzero a ha,mul_zero] at hh
      have hd:d=0:=(mul_eq_zero.mp hh).resolve_right hga
      have hz:u=0:=by rw [←he,hd,zero_smul]
      exact huNZ hz
    intro i hi hgi
    have hui:u i=0:=by simp [u,Pi.mul_apply,hlzero i hi]
    exact two_kernel_words_coordinate_zero666 f hker g u hgz huK hg0 hne i hgi hui
  · have hsub:K∙f u≤L:=(Submodule.span_singleton_le_iff_mem _ _).mpr huL
    have he:K∙f u=L:=by
      apply Submodule.eq_of_le_of_finrank_le hsub
      rw [finrank_span_singleton hu]
      exact himage
    obtain ⟨d,hd⟩:=Submodule.mem_span_singleton.mp (he.symm ▸ hvL)
    let h:=v-d•u
    have hh:h∈f.ker:=by
      apply LinearMap.mem_ker.mpr
      rw [show h=v-d•u from rfl,map_sub,map_smul,hd,sub_self]
    have hratio(i:X) (hi:c₁ i≠0):h i=(c₀ i/c₁ i)*g i:=by
      have hg':c₁ i*w i=g i:=congrFun hg i
      change c₀ i*w i-d*(c₀ i*l i)=(c₀ i/c₁ i)*g i
      rw [hlzero i hi,mul_zero,mul_zero,sub_zero,←hg']
      field_simp [hi]
    have hne:∀d':K,d'•g≠h:=by
      intro d' he'
      have hA:=congrFun he' a
      have hB:=congrFun he' b
      change d'*g a=h a at hA
      change d'*g b=h b at hB
      rw [hratio a ha] at hA
      rw [hratio b hb] at hB
      exact hRatio ((mul_right_cancel₀ hga hA).symm.trans (mul_right_cancel₀ hgb hB))
    intro i hi hgi
    exact two_kernel_words_coordinate_zero666 f hker g h hgz hh hg0 hne i hgi
      (by rw [hratio i hi,hgi,mul_zero])

#print axioms two_kernel_words_coordinate_zero666
#print axioms two_multiplier_killed_ratio_colooops666
end M3Odd222
