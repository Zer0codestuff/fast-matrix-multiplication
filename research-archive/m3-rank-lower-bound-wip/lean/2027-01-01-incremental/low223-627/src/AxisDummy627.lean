import RawGeometry627
import AxisFrame730
import ChartFrames730
/-! Nondegenerate AB crossing gives an actual third Q axis in the common
annihilator, with no dummy chart parameter or extra gauge assumption. -/
open scoped Matrix BigOperators
namespace M3Low627
open M3Low223 M3Foundation M3Native M3Conductor M3Atoms M3Weighted233 M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

structure AxisComplement627 (a b r s:Vec3 K) where
  v:Vec3 K
  hn:v≠0
  hr:dotProduct r v=0
  hs:dotProduct s v=0
  hLI:LinearIndependent K (![a,b,v]:Fin 3→Vec3 K)

theorem axisComplement627_exists (a b r s:Vec3 K)
    (hli:LinearIndependent K (![a,b]:Fin 2→Vec3 K))
    (har:dotProduct r a≠0) (hbr:dotProduct r b=0)
    (has:dotProduct s a=0) (hbs:dotProduct s b≠0):
    Nonempty (AxisComplement627 a b r s):=by
  classical
  let L:=Submodule.span K ({a,b}:Set (Vec3 K))
  have hl:Module.finrank K L=2:=by
    change Module.finrank K (Submodule.span K ({a,b}:Set (Vec3 K)))=2
    rw [←pair_range730 a b,finrank_span_eq_card hli,Fintype.card_fin]
  have htop:L≠⊤:=by
    intro he
    rw [he,finrank_top] at hl
    have h3:Module.finrank K (Vec3 K)=3:=by simp [Module.finrank_pi_fintype]
    rw [h3] at hl
    omega
  have hex:∃x:Vec3 K,x∉L:=by
    by_contra! h
    exact htop (Submodule.eq_top_iff'.mpr h)
  obtain ⟨x,hx⟩:=hex
  let c:=dotProduct r x/dotProduct r a
  let d:=dotProduct s x/dotProduct s b
  let v:=x-c•a-d•b
  have hvm:v∉L:=by
    intro hv
    have ha:a∈L:=Submodule.subset_span (by simp)
    have hb:b∈L:=Submodule.subset_span (by simp)
    have hm:=L.add_mem (L.add_mem hv (L.smul_mem d hb)) (L.smul_mem c ha)
    apply hx
    convert hm using 1
    dsimp [v]
    abel
  have hn:v≠0:=fun hv=>hvm (hv ▸ L.zero_mem)
  have hr:dotProduct r v=0:=by
    simp [v,dotProduct_sub,dotProduct_smul,smul_eq_mul,hbr,c,div_mul_cancel₀ _ har]
  have hs:dotProduct s v=0:=by
    simp [v,dotProduct_sub,dotProduct_smul,smul_eq_mul,has,d,div_mul_cancel₀ _ hbs]
  exact ⟨⟨v,hn,hr,hs,extend_two_axes730 a b v hli hvm⟩⟩

theorem Qcomplement627 (R:Raw627 K):
    Nonempty (AxisComplement627 (R.A.col 0) (R.A.col 1) (R.B.row 1) (R.B.row 0)):=by
  have G:=raw627_geometry R
  obtain ⟨h0,h1,h2,h3⟩:=raw627_AB_tree R G
  have hli:LinearIndependent K (![R.A.col 0,R.A.col 1]:Fin 2→Vec3 K):=by
    have he:(![R.A.col 0,R.A.col 1]:Fin 2→Vec3 K)=R.A.col:=by funext j;fin_cases j <;>rfl
    rw [he];exact G.AcolLI
  exact axisComplement627_exists _ _ _ _ hli h2 h3 h0 h1

theorem Scomplement627 (R:Raw627 K):
    ∃ S:AxisComplement627 (R.B.col 0) (R.B.col 1) (R.C.row 2) (R.C.row 1),
      dotProduct (R.C.row 0) S.v≠0:=by
  have G:=raw627_geometry R
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=raw627_BC_tree R G
  have hli:LinearIndependent K (![R.B.col 0,R.B.col 1]:Fin 2→Vec3 K):=by
    have he:(![R.B.col 0,R.B.col 1]:Fin 2→Vec3 K)=R.B.col:=by funext j;fin_cases j <;>rfl
    rw [he];exact G.BcolLI
  obtain ⟨S⟩:=axisComplement627_exists _ _ _ _ hli h4 h5 h2 h3
  refine ⟨S,?_⟩
  intro hz
  let F:=Frame3.ofRows R.C.row G.CrowLI
  have he:F.M.mulVec S.v=0:=by
    funext i
    change dotProduct (R.C.row i) S.v=0
    fin_cases i
    · exact hz
    · exact S.hs
    · exact S.hr
  have hh:=congrArg (F.N.mulVec) he
  rw [Matrix.mulVec_mulVec,F.NM,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
  exact S.hn hh

#print axioms axisComplement627_exists
#print axioms Qcomplement627
#print axioms Scomplement627
end M3Low627
