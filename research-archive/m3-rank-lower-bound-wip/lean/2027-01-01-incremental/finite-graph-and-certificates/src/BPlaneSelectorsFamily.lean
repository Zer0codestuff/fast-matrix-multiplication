import BPlaneCoreFamily

/- SOURCE PlaneSevenSupport.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- A rank-one selector with one distinguished exterior label becomes a
new actual atom when its other possible active labels admit individual
rank-one W probes. This is the common terminal of the two plane7 cases. -/
theorem selector_support_is_atom {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21) (J:Finset I) (q p:Fin 3→K)
    (hq:q≠0) (hp:p≠0) (x:I) (hV:T.V x∈pointBank q)
    (hx:T.alpha (Matrix.vecMulVec q p) x≠0)
    (hother:∀i∉J,i≠x→T.alpha (Matrix.vecMulVec q p) i=0)
    (hprobe:∀i∈J,∃a r:Fin 3→K,T.gamma (Matrix.vecMulVec a r) i≠0∧
      ∀l∈J,l≠i→T.gamma (Matrix.vecMulVec a r) l=0):
    CAtom T.rotate (activeSlice T.rotate (Matrix.vecMulVec q p)) ∧ x∈activeSlice T.rotate (Matrix.vecMulVec q p):=by
  classical
  let A:=Matrix.vecMulVec q p
  let G:=activeSlice T.rotate A
  have hbank:∀i∈G,T.V i∈pointBank q:=by
    intro i hi
    by_cases he:i=x
    · simpa [he] using hV
    have hα:T.alpha A i≠0:=(Finset.mem_filter.mp hi).2
    have hiJ:i∈J:=by by_contra hn;exact hα (hother i hn he)
    obtain ⟨a,r,hγ,hothers⟩:=hprobe i hiJ
    apply pointBank_of_projected_zero q hq
    intro φ hφ s
    have hsum:=selector_projection_zero h.1 J q p φ hφ x hV hother a r s
    rw [Finset.sum_eq_single i] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_left (mul_ne_zero hα hγ)
    · intro l hl hli
      rw [hothers l hl hli,mul_zero,zero_mul]
    · exact fun hn=>False.elim (hn hiJ)
  have hcap:=strong_pointCapacity h.1.rotate (by simp) (by simp) (by simp) hI q hq G hbank
  have hmin:=rankOne_support_mass h.1.rotate q p hq hp
  have hG3:G.card=3:=by
    change 3≤G.card at hmin
    omega
  exact ⟨⟨hG3,q,p,hq,hp,rfl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

/-- Two B triples with independent fixed W columns give rank-one probes
that isolate every one of their six literal W factors. -/
theorem B_pair_individual_probes {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (t u b d:Fin 3→K) (ht:t≠0) (hu:u≠0) (hb:b≠0) (hd:d≠0)
    (G H:Finset I) (hG:G=activeSlice T.rotate.rotate (Matrix.vecMulVec t b))
    (hH:H=activeSlice T.rotate.rotate (Matrix.vecMulVec u d))
    (hG3:G.card=3) (hH3:H.card=3) (hGH:Disjoint G H)
    (htu:t∉K∙u) (hut:u∉K∙t):
    ∀i∈G∪H,∃a r:Fin 3→K,T.gamma (Matrix.vecMulVec a r) i≠0∧
      ∀l∈G∪H,l≠i→T.gamma (Matrix.vecMulVec a r) l=0:=by
  classical
  subst G;subst H
  obtain ⟨v,w,hvw,hrec⟩:=rankOne_support3_reciprocal h.1.rotate.rotate t b ht hb (by simp) hG3
  obtain ⟨v',w',hvw',hrec'⟩:=rankOne_support3_reciprocal h.1.rotate.rotate u d hu hd (by simp) hH3
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · let x:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨i,hi⟩
    obtain ⟨r,hru,hrt⟩:=separator_line u t hu htu
    let a:Fin 3→K:=T.rotate.rotate.gamma (Matrix.vecMulVec t b) i • w x
    refine ⟨a,r,?_,?_⟩
    · rw [gamma_outer_wRow,wRow_outer T r i t (v x) (hvw x).1,smul_dotProduct,dotProduct_comm (v x) a]
      have htest:dotProduct a (v x)=1:=by unfold a;simpa using reciprocal_test v w (fun z=>T.rotate.rotate.gamma (Matrix.vecMulVec t b) z) hrec x x
      rw [htest,smul_eq_mul,mul_one];exact hrt
    · intro l hl hli
      rcases Finset.mem_union.mp hl with hl|hl
      · let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨l,hl⟩
        rw [gamma_outer_wRow,wRow_outer T r l t (v y) (hvw y).1,smul_dotProduct,dotProduct_comm (v y) a]
        have htest:dotProduct a (v y)=0:=by
          unfold a;rw [reciprocal_test v w (fun z=>T.rotate.rotate.gamma (Matrix.vecMulVec t b) z) hrec x y]
          exact if_neg (fun he=>hli (congrArg Subtype.val he).symm)
        simp [htest]
      · let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec u d)}:=⟨l,hl⟩
        rw [gamma_outer_wRow,wRow_outer T r l u (v' y) (hvw' y).1,hru,zero_smul,zero_dotProduct]
  · let x:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec u d)}:=⟨i,hi⟩
    obtain ⟨r,hrt,hru⟩:=separator_line t u ht hut
    let a:Fin 3→K:=T.rotate.rotate.gamma (Matrix.vecMulVec u d) i • w' x
    refine ⟨a,r,?_,?_⟩
    · rw [gamma_outer_wRow,wRow_outer T r i u (v' x) (hvw' x).1,smul_dotProduct,dotProduct_comm (v' x) a]
      have htest:dotProduct a (v' x)=1:=by unfold a;simpa using reciprocal_test v' w' (fun z=>T.rotate.rotate.gamma (Matrix.vecMulVec u d) z) hrec' x x
      rw [htest,smul_eq_mul,mul_one];exact hru
    · intro l hl hli
      rcases Finset.mem_union.mp hl with hl|hl
      · let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨l,hl⟩
        rw [gamma_outer_wRow,wRow_outer T r l t (v y) (hvw y).1,hrt,zero_smul,zero_dotProduct]
      · let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec u d)}:=⟨l,hl⟩
        rw [gamma_outer_wRow,wRow_outer T r l u (v' y) (hvw' y).1,smul_dotProduct,dotProduct_comm (v' y) a]
        have htest:dotProduct a (v' y)=0:=by
          unfold a;rw [reciprocal_test v' w' (fun z=>T.rotate.rotate.gamma (Matrix.vecMulVec u d) z) hrec' x y]
          exact if_neg (fun he=>hli (congrArg Subtype.val he).symm)
        simp [htest]

end M3Graph

#print axioms M3Graph.selector_support_is_atom
#print axioms M3Graph.B_pair_individual_probes

/- SOURCE PlaneSevenPairCancellation.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- Within the selected physical plane, a probe supported on two literal
labels in one old A station forces the coefficient of either probed label
to vanish, provided its reciprocal row is independent of the other's.
This is the common one-extra and four-extra cancellation step. -/
theorem selector_pair_zero {T:Tape} (h:T.BrentExact) (J:Finset I) (q p u v w:Fin 3→K)
    (hq:q≠0) (hu:u∉K∙q) (hvw:LinearIndependent K (![v,w]:Fin 2→Fin 3→K))
    (x e f:I) (hef:e≠f) (he:e∈J) (hf:f∈J) (hV:T.V x∈pointBank q)
    (hother:∀i∉J,i≠x→T.alpha (Matrix.vecMulVec q p) i=0)
    (hVe:T.V e=Matrix.vecMulVec u v) (hVf:T.V f=Matrix.vecMulVec u w)
    (a r:Fin 3→K) (hγ:T.gamma (Matrix.vecMulVec a r) e≠0)
    (hprobe:∀l∈J,l≠e→l≠f→T.gamma (Matrix.vecMulVec a r) l=0):
    T.alpha (Matrix.vecMulVec q p) e=0:=by
  classical
  obtain ⟨φ,hφ,hφu⟩:=separator_line q u hq hu
  let A:=Matrix.vecMulVec q p
  let C:=Matrix.vecMulVec a r
  let c:=T.alpha A e*T.gamma C e*dotProduct φ u
  let d:=T.alpha A f*T.gamma C f*dotProduct φ u
  have hz:c • v + d • w=0:=by
    ext s
    have hs:=selector_projection_zero h J q p φ hφ x hV hother a r s
    have hsub:({e,f}:Finset I)⊆J:=by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact he
      · exact hf
    have heq:∑ i∈({e,f}:Finset I),T.alpha A i*T.gamma C i*dotProduct φ (fun t=>T.V i t s)=
        ∑ i∈J,T.alpha A i*T.gamma C i*dotProduct φ (fun t=>T.V i t s):=by
      apply Finset.sum_subset hsub
      intro i hi hin
      have hne:i≠e:=by intro he;subst i;exact hin (by simp)
      have hnf:i≠f:=by intro hf;subst i;exact hin (by simp)
      rw [hprobe i hi hne hnf,mul_zero,zero_mul]
    rw [←heq] at hs
    simp only [Finset.sum_insert (show e∉({f}:Finset I) from by simpa using hef), Finset.sum_singleton,hVe,hVf,projected_outer_row] at hs
    change c*v s+d*w s=0
    dsimp [c,d]
    convert hs using 1 <;> ring
  have hlin:=Fintype.linearIndependent_iff.mp hvw (![(c:K),d]:Fin 2→K) (by simpa [Fin.sum_univ_two] using hz)
  have hc:c=0:=hlin 0
  have ha0:T.alpha A e=0:=by
    dsimp [c] at hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hφu)).resolve_right hγ
  exact ha0

/-- A rank-one exterior selector becomes an actual new A atom as soon as
all non-B extras are killed.  No assertion about a particular incidence
configuration is hidden in this reusable terminal lemma. -/
theorem selector_reduce_plane {T:Tape} (J G:Finset I) (q p:Fin 3→K) (x:I)
    (hsub:G⊆J) (hout:∀i∉J,i≠x→T.alpha (Matrix.vecMulVec q p) i=0)
    (hex:∀i∈J,i∉G→T.alpha (Matrix.vecMulVec q p) i=0):
    ∀i∉G,i≠x→T.alpha (Matrix.vecMulVec q p) i=0:=by
  intro i hi hix
  by_cases hJ:i∈J
  · exact hex i hJ hi
  · exact hout i hJ hix
end M3Graph
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
/-- Two distinct literal reciprocal rows of a three-term station are
linearly independent, keeping all native scaling coefficients. -/
theorem reciprocal_pair_independent {G:Finset I} (b d:G→Fin 3→K) (g:G→K)
    (h:∀i j,g i*dotProduct (d i) (b j)=if i=j then 1 else 0)
    (i j:G) (hn:i≠j):LinearIndependent K (![b i,b j]:Fin 2→Fin 3→K):=by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hsum:c 0 • b i + c 1 • b j=0:=by simpa [Fin.sum_univ_two] using hc
  have hci:=congrArg (fun x:Fin 3→K=>dotProduct (g i • d i) x) hsum
  have hcj:=congrArg (fun x:Fin 3→K=>dotProduct (g j • d j) x) hsum
  simp only [dotProduct_add,dotProduct_smul,dotProduct_zero,smul_eq_mul,reciprocal_test b d g h,if_pos rfl,if_neg hn,if_neg hn.symm,mul_one,mul_zero,add_zero,zero_add] at hci hcj
  intro k;fin_cases k
  · simpa using hci
  · simpa using hcj
end M3Graph

#print axioms M3Graph.selector_pair_zero
#print axioms M3Graph.reciprocal_pair_independent

/- SOURCE PlaneSevenSelector.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- The column of an outer product is a scalar multiple of its first vector. -/
theorem vecOuter_mem_pointBank (q r:Fin 3→K):Matrix.vecMulVec q r∈pointBank q:=by
  intro j
  have he:(fun i=>Matrix.vecMulVec q r i j)=r j • q:=by
    funext i
    simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q)

/-- Exact seven-plane selection, with the selected literal physical column
and its distinction from every old A column recorded explicitly. -/
theorem exact_plane7_physical_selector {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0) (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (J:Finset I) (hJ7:J.card=7) (hJ:∀i∈J,wRow T r i=0)
    (hn:∀i∉J,wRow T r i≠0) (x:I) (hx:x∈activeSlice T (Matrix.vecMulVec a r))
    (hcover:∀G:Finset I,CAtom T.rotate G→x∉G):
    ∃q:Fin 3→K,q≠0 ∧ wRow T r x≠0 ∧ T.V x=Matrix.vecMulVec q r ∧
      T.alpha (Matrix.vecMulVec q (wRow T r x)) x=1 ∧
      (∀i∉J,i≠x→T.alpha (Matrix.vecMulVec q (wRow T r x)) i=0) ∧
      ∀u p:Fin 3→K,u≠0→p≠0→(activeSlice T.rotate (Matrix.vecMulVec u p)).card=3→u∉K∙q:=by
  classical
  obtain ⟨q,hq,hw,hα,hout⟩:=exact_seven_selector h.1 hI a r ha hr hC3 J hJ7 hJ
    (fun i hi=>hn i (Finset.mem_sdiff.mp hi).2) x hx
  have hxJ:x∉J:=fun hxJ=>hw (hJ x hxJ)
  have hV:=selector_literal_V h.1 J r q hr x hxJ hw hJ hα hout
  refine ⟨q,hq,hw,hV,hα,hout,?_⟩
  intro u p hu hp h3 huq
  let G:=activeSlice T.rotate (Matrix.vecMulVec u p)
  have hxG:x∉G:=hcover G ⟨h3,u,p,hu,hp,rfl⟩
  have hVbank:∀i∈G,T.V i∈pointBank u:=by
    intro i hi
    have hb:=rankOne_support3_bank h.1.rotate u p hu hp (by simp) h3
    exact hb ▸ activeU_mem T.rotate G i hi
  have hqu:q∈K∙u:=by
    obtain ⟨z,hz⟩:=Submodule.mem_span_singleton.mp huq
    have hz0:z≠0:=by intro he;rw [he,zero_smul] at hz;exact hu hz.symm
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z⁻¹,?_⟩
    rw [←hz,smul_smul,inv_mul_cancel₀ hz0,one_smul]
  have hxbank:T.V x∈pointBank u:=by
    rw [hV]
    intro j
    exact (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hqu)) ((vecOuter_mem_pointBank q r) j)
  have hc:=strong_pointCapacity h.1.rotate (by simp) (by simp) (by simp) hI u hu (insert x G)
    (fun i hi=>by rcases Finset.mem_insert.mp hi with rfl|hi
                  · exact hxbank
                  · exact hVbank i hi)
  rw [Finset.card_insert_of_notMem hxG] at hc
  change G.card+1≤3 at hc
  change G.card=3 at h3
  omega

end M3Graph

#print axioms M3Graph.exact_plane7_physical_selector

/- SOURCE PlaneSevenOneProbe.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- Isolate a specified first-B label and a new label sharing its W row.
The extra W column lies in the same 2-plane, but outside either old point. -/
theorem B_shared_one_probe {T:Tape} (h:T.BrentExact)
    (t u b d z:Fin 3→K) (ht:t≠0) (hb:b≠0) (hu:u≠0) (hd:d≠0)
    (htu:t∉K∙u) (c₁ c₂:K) (hc₁:c₁≠0) (hz:z=c₁ • t+c₂ • u)
    (G H:Finset I) (hG:G=activeSlice T.rotate.rotate (Matrix.vecMulVec t b))
    (hH:H=activeSlice T.rotate.rotate (Matrix.vecMulVec u d)) (hG3:G.card=3) (hH3:H.card=3)
    (k e:I) (hk:k∈G) (he:e∉G∪H) (p:Fin 3→K) (θ:K) (hθ:θ≠0)
    (hWk:T.W k=Matrix.vecMulVec t (θ • p)) (hWe:T.W e=Matrix.vecMulVec z p):
    ∃A R:Fin 3→K,T.gamma (Matrix.vecMulVec A R) e≠0∧
      ∀l∈insert e (G∪H),l≠e→l≠k→T.gamma (Matrix.vecMulVec A R) l=0:=by
  classical
  subst G;subst H
  obtain ⟨v,w,hvw,hrec⟩:=rankOne_support3_reciprocal h.rotate.rotate t b ht hb (by simp) hG3
  obtain ⟨v',w',hvw',hrec'⟩:=rankOne_support3_reciprocal h.rotate.rotate u d hu hd (by simp) hH3
  let x:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨k,hk⟩
  obtain ⟨R,hRu,hRt⟩:=separator_line u t hu htu
  let A:Fin 3→K:=T.rotate.rotate.gamma (Matrix.vecMulVec t b) k • w x
  have htest:∀y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)},dotProduct A (v y)=if x=y then 1 else 0:=by
    intro y; exact reciprocal_test v w (fun z=>T.rotate.rotate.gamma (Matrix.vecMulVec t b) z) hrec x y
  have hrow:v x=θ • p:=by
    obtain ⟨i,hi⟩:=M3Pointcap.exists_nonzero_coord ht
    have heq:Matrix.vecMulVec t (v x)=Matrix.vecMulVec t (θ • p):=(hvw x).1.symm.trans hWk
    funext j
    have h':=congrFun (congrFun heq i) j
    exact mul_left_cancel₀ hi h'
  have hp:dotProduct A p≠0:=by
    intro hh
    have hv:=htest x
    rw [hrow,dotProduct_smul,hh,smul_zero,if_pos rfl] at hv
    exact zero_ne_one hv
  have hz':dotProduct R z≠0:=by
    rw [hz,dotProduct_add,dotProduct_smul,dotProduct_smul,hRu,smul_zero,add_zero,smul_eq_mul]
    exact mul_ne_zero hc₁ hRt
  refine ⟨A,R,?_,?_⟩
  · rw [gamma_outer_wRow,wRow_outer T R e z p hWe,smul_dotProduct,dotProduct_comm p A]
    exact mul_ne_zero hz' hp
  · intro l hl hle hlk
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hl).resolve_left hle) with hl|hl
    · let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨l,hl⟩
      rw [gamma_outer_wRow,wRow_outer T R l t (v y) (hvw y).1,smul_dotProduct,dotProduct_comm (v y) A,htest y]
      have hn:x≠y:=fun he=>hlk (congrArg Subtype.val he).symm
      simp [hn]
    · let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec u d)}:=⟨l,hl⟩
      rw [gamma_outer_wRow,wRow_outer T R l u (v' y) (hvw' y).1,hRu,zero_smul,zero_dotProduct]
end M3Graph

#print axioms M3Graph.B_shared_one_probe

/- SOURCE PlaneSevenFourProbe.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- Four extras comprise two reciprocal A pairs. A rank-one probe annihilates
the entire old B column bank and the other A row, while selecting the
specified extra in the first A pair. -/
theorem four_extra_pair_probe {T:Tape} (J G H:Finset I) (e f:I)
    (hJ:J=G∪H∪{e,f}) (t t' p p':Fin 3→K)
    (ht:t≠0) (hp':p'≠0) (ht':t'∉K∙t) (hpp:p∉K∙p')
    (hG:∀i∈G,T.W i∈pointBank t) (hH:∀i∈H,(T.W i).transpose∈pointBank p')
    (hWe:T.W e=Matrix.vecMulVec t' p):
    ∃A R:Fin 3→K,T.gamma (Matrix.vecMulVec A R) e≠0∧
      ∀l∈J,l≠e→l≠f→T.gamma (Matrix.vecMulVec A R) l=0:=by
  classical
  obtain ⟨R,hRt,hRt'⟩:=separator_line t t' ht ht'
  obtain ⟨A,hAp',hAp⟩:=separator_line p' p hp' hpp
  refine ⟨A,R,?_,?_⟩
  · rw [gamma_outer_wRow,wRow_outer T R e t' p hWe,smul_dotProduct,dotProduct_comm p A]
    exact mul_ne_zero hRt' hAp
  · intro l hl hle hlf
    rw [hJ] at hl
    rcases Finset.mem_union.mp hl with hl|hl
    · rcases Finset.mem_union.mp hl with hl|hl
      · obtain ⟨b,hb⟩:=pointBank_outer_exists t (T.W l) (hG l hl)
        rw [gamma_outer_wRow,wRow_outer T R l t b hb,hRt,zero_smul,zero_dotProduct]
      · obtain ⟨u,hu⟩:=pointBank_outer_exists p' (T.W l).transpose (hH l hl)
        have hW:T.W l=Matrix.vecMulVec u p':=by
          have hh:=congrArg Matrix.transpose hu
          simpa [Matrix.transpose_transpose,Matrix.transpose_vecMulVec] using hh
        rw [gamma_outer_wRow,wRow_outer T R l u p' hW,smul_dotProduct,dotProduct_comm p' A,hAp',smul_zero]
    · simp [hle,hlf] at hl
end M3Graph

#print axioms M3Graph.four_extra_pair_probe

/- SOURCE PlaneSevenLocalClosures.lean -/
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- The two-B plane7 case, with one extra outside the two B supports but
sharing an A atom with one of their labels. All auxiliary hypotheses are
literal physical station/reciprocity conditions, not an oracle. -/
theorem exact_seven_one_extra {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0) (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (J:Finset I) (hJ7:J.card=7) (hJ:∀i∈J,wRow T r i=0)
    (hn:∀i∉J,wRow T r i≠0) (x:I) (hx:x∈activeSlice T (Matrix.vecMulVec a r))
    (hcover:∀G:Finset I,CAtom T.rotate G→x∉G)
    (t u b d z:Fin 3→K) (ht:t≠0) (hb:b≠0) (hu:u≠0) (hd:d≠0)
    (htu:t∉K∙u) (hut:u∉K∙t) (c₁ c₂:K) (hc₁:c₁≠0) (hz:z=c₁ • t+c₂ • u)
    (G H:Finset I) (hG:G=activeSlice T.rotate.rotate (Matrix.vecMulVec t b))
    (hH:H=activeSlice T.rotate.rotate (Matrix.vecMulVec u d)) (hG3:G.card=3) (hH3:H.card=3) (hGH:Disjoint G H)
    (k e:I) (hk:k∈G) (he:e∉G∪H) (hset:J=insert e (G∪H))
    (q₀ p₀ v w:Fin 3→K) (hq₀:q₀≠0) (hp₀:p₀≠0)
    (hA3:(activeSlice T.rotate (Matrix.vecMulVec q₀ p₀)).card=3)
    (θ:K) (hθ:θ≠0) (hWk:T.W k=Matrix.vecMulVec t (θ • p₀)) (hWe:T.W e=Matrix.vecMulVec z p₀)
    (hVe:T.V e=Matrix.vecMulVec q₀ v) (hVk:T.V k=Matrix.vecMulVec q₀ w)
    (hvw:LinearIndependent K (![v,w]:Fin 2→Fin 3→K)):False:=by
  classical
  obtain ⟨q,hq,hp,hV,hα,hout,hold⟩:=exact_plane7_physical_selector h hI a r ha hr hC3 J hJ7 hJ hn x hx hcover
  have hbank:T.V x∈pointBank q:=by
    rw [hV]
    exact vecOuter_mem_pointBank q r
  obtain ⟨A,R,hγ,hprobe⟩:=B_shared_one_probe h.1 t u b d z ht hb hu hd htu c₁ c₂ hc₁ hz G H hG hH hG3 hH3 k e hk he p₀ θ hθ hWk hWe
  have hne:e≠k:=fun heq=>he (Finset.mem_union.mpr (Or.inl (heq.symm ▸ hk)))
  have heJ:e∈J:=by simp [hset]
  have hkJ:k∈J:=by simp [hset,hk]
  have hαe:=selector_pair_zero h.1 J q (wRow T r x) q₀ v w hq (hold q₀ p₀ hq₀ hp₀ hA3) hvw x e k hne heJ hkJ hbank hout hVe hVk A R hγ
    (fun l hl hle hlk=>hprobe l (hset ▸ hl) hle hlk)
  have hout':∀i∉G∪H,i≠x→T.alpha (Matrix.vecMulVec q (wRow T r x)) i=0:=by
    intro i hi hix
    by_cases hie:i=e
    · simpa [hie] using hαe
    · apply hout i _ hix
      rw [hset];simp [hie,hi]
  have hprobe' :=B_pair_individual_probes h hI t u b d ht hu hb hd G H hG hH hG3 hH3 hGH htu hut
  have hA:=selector_support_is_atom h hI (G∪H) q (wRow T r x) hq hp x hbank (by rw [hα];exact one_ne_zero) hout' hprobe'
  exact hcover _ hA.1 hA.2

/-- A single B station also admits individual W probes. -/
theorem B_single_individual_probes {T:Tape} (h:T.BrentExact)
    (t b:Fin 3→K) (ht:t≠0) (hb:b≠0) (G:Finset I)
    (hG:G=activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) (hG3:G.card=3):
    ∀i∈G,∃a r:Fin 3→K,T.gamma (Matrix.vecMulVec a r) i≠0∧∀l∈G,l≠i→T.gamma (Matrix.vecMulVec a r) l=0:=by
  classical
  subst G
  obtain ⟨v,w,hvw,hrec⟩:=rankOne_support3_reciprocal h.rotate.rotate t b ht hb (by simp) hG3
  obtain ⟨j,hj⟩:=M3Pointcap.exists_nonzero_coord ht
  let r:Fin 3→K:=Pi.single j 1
  have hrt:dotProduct r t≠0:=by simpa [r,dotProduct,Pi.single_apply,ite_mul] using hj
  intro i hi
  let x:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨i,hi⟩
  let a:Fin 3→K:=T.rotate.rotate.gamma (Matrix.vecMulVec t b) i • w x
  have htest:∀y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)},dotProduct a (v y)=if x=y then 1 else 0:=by
    intro y; exact reciprocal_test v w (fun z=>T.rotate.rotate.gamma (Matrix.vecMulVec t b) z) hrec x y
  refine ⟨a,r,?_,?_⟩
  · rw [gamma_outer_wRow,wRow_outer T r i t (v x) (hvw x).1,smul_dotProduct,dotProduct_comm (v x) a,htest x,if_pos rfl,smul_eq_mul,mul_one]
    exact hrt
  · intro l hl hli
    let y:{i // i∈activeSlice T.rotate.rotate (Matrix.vecMulVec t b)}:=⟨l,hl⟩
    rw [gamma_outer_wRow,wRow_outer T r l t (v y) (hvw y).1,smul_dotProduct,dotProduct_comm (v y) a,htest y]
    have hxne:x≠y:=fun he=>hli (congrArg Subtype.val he).symm
    simp [hxne]
end M3Graph
namespace M3Graph
open scoped BigOperators Matrix
open M3Foundation M3Native M3Atoms M3Integration M3Conductor M3PlaneFilter
variable {K I:Type*} [Field K] [IsAlgClosed K] [Fintype I] [DecidableEq I]
local notation "Tape" => MatrixTape K (Fin 3) (Fin 3) (Fin 3) I

/-- The one-B exact plane7 closure, for four literal extras split into two
A pairs. The pair frame properties are extracted from old reciprocal
stations in the incidence wrapper. -/
theorem exact_seven_four_extras {T:Tape} (h:T.IsMinimal) (hI:Fintype.card I≤21)
    (a r:Fin 3→K) (ha:a≠0) (hr:r≠0) (hC3:(activeSlice T (Matrix.vecMulVec a r)).card=3)
    (J:Finset I) (hJ7:J.card=7) (hJ:∀i∈J,wRow T r i=0)
    (hn:∀i∉J,wRow T r i≠0) (x:I) (hx:x∈activeSlice T (Matrix.vecMulVec a r))
    (hcover:∀G:Finset I,CAtom T.rotate G→x∉G)
    (t b:Fin 3→K) (ht:t≠0) (hb:b≠0) (G:Finset I)
    (hG:G=activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) (hG3:G.card=3)
    (e f g k:I) (hef:e≠f) (hgk:g≠k) (hset:J=G∪{e,f}∪{g,k})
    (q₁ p₁ q₂ p₂ w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄:Fin 3→K)
    (hq₁:q₁≠0) (hp₁:p₁≠0) (hq₂:q₂≠0) (hp₂:p₂≠0)
    (h12:p₁∉K∙p₂) (h21:p₂∉K∙p₁)
    (hA₁:(activeSlice T.rotate (Matrix.vecMulVec q₁ p₁)).card=3)
    (hA₂:(activeSlice T.rotate (Matrix.vecMulVec q₂ p₂)).card=3)
    (hW₁:T.W e=Matrix.vecMulVec w₁ p₁) (hW₂:T.W f=Matrix.vecMulVec w₂ p₁)
    (hW₃:T.W g=Matrix.vecMulVec w₃ p₂) (hW₄:T.W k=Matrix.vecMulVec w₄ p₂)
    (hw₁:w₁∉K∙t) (hw₂:w₂∉K∙t) (hw₃:w₃∉K∙t) (hw₄:w₄∉K∙t)
    (hV₁:T.V e=Matrix.vecMulVec q₁ v₁) (hV₂:T.V f=Matrix.vecMulVec q₁ v₂)
    (hV₃:T.V g=Matrix.vecMulVec q₂ v₃) (hV₄:T.V k=Matrix.vecMulVec q₂ v₄)
    (hv₁₂:LinearIndependent K (![v₁,v₂]:Fin 2→Fin 3→K))
    (hv₂₁:LinearIndependent K (![v₂,v₁]:Fin 2→Fin 3→K))
    (hv₃₄:LinearIndependent K (![v₃,v₄]:Fin 2→Fin 3→K))
    (hv₄₃:LinearIndependent K (![v₄,v₃]:Fin 2→Fin 3→K)):False:=by
  classical
  obtain ⟨q,hq,hp,hV,hα,hout,hold⟩:=exact_plane7_physical_selector h hI a r ha hr hC3 J hJ7 hJ hn x hx hcover
  have hbank:T.V x∈pointBank q:=by
    rw [hV]
    exact vecOuter_mem_pointBank q r
  have hGbank:∀i∈G,T.W i∈pointBank t:=by
    intro i hi
    have hb:=rankOne_support3_bank h.1.rotate.rotate t b ht hb (by simp) (hG ▸ hG3)
    exact hb ▸ activeU_mem T.rotate.rotate (activeSlice T.rotate.rotate (Matrix.vecMulVec t b)) i (hG ▸ hi)
  have hpair₁:∀i∈({e,f}:Finset I),(T.W i).transpose∈pointBank p₁:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [hW₁,Matrix.transpose_vecMulVec]
      exact vecOuter_mem_pointBank p₁ w₁
    · have he':i=f:=Finset.mem_singleton.mp hi
      subst i;rw [hW₂,Matrix.transpose_vecMulVec]
      exact vecOuter_mem_pointBank p₁ w₂
  have hpair₂:∀i∈({g,k}:Finset I),(T.W i).transpose∈pointBank p₂:=by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · rw [hW₃,Matrix.transpose_vecMulVec]
      exact vecOuter_mem_pointBank p₂ w₃
    · have he':i=k:=Finset.mem_singleton.mp hi
      subst i;rw [hW₄,Matrix.transpose_vecMulVec]
      exact vecOuter_mem_pointBank p₂ w₄
  have hset':J=G∪{g,k}∪{e,f}:=by rw [hset];ext i;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
  have hs₁:J=G∪{g,k}∪{f,e}:=by rw [hset'];ext i;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
  have hs₂:J=G∪{e,f}∪{k,g}:=by rw [hset];ext i;simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton];tauto
  have heJ:e∈J:=by simp [hset]
  have hfJ:f∈J:=by simp [hset]
  have hgJ:g∈J:=by simp [hset]
  have hkJ:k∈J:=by simp [hset]
  obtain ⟨P₁,R₁,hγ₁,hpr₁⟩:=four_extra_pair_probe J G {g,k} e f hset' t w₁ p₁ p₂ ht hp₂ hw₁ h12 hGbank hpair₂ hW₁
  obtain ⟨P₂,R₂,hγ₂,hpr₂⟩:=four_extra_pair_probe J G {g,k} f e hs₁ t w₂ p₁ p₂ ht hp₂ hw₂ h12 hGbank hpair₂ hW₂
  obtain ⟨P₃,R₃,hγ₃,hpr₃⟩:=four_extra_pair_probe J G {e,f} g k hset t w₃ p₂ p₁ ht hp₁ hw₃ h21 hGbank hpair₁ hW₃
  obtain ⟨P₄,R₄,hγ₄,hpr₄⟩:=four_extra_pair_probe J G {e,f} k g hs₂ t w₄ p₂ p₁ ht hp₁ hw₄ h21 hGbank hpair₁ hW₄
  let p:=wRow T r x
  have hq₁':q₁∉K∙q:=hold q₁ p₁ hq₁ hp₁ hA₁
  have hq₂':q₂∉K∙q:=hold q₂ p₂ hq₂ hp₂ hA₂
  have z₁:=selector_pair_zero h.1 J q p q₁ v₁ v₂ hq hq₁' hv₁₂ x e f hef heJ hfJ hbank hout hV₁ hV₂ P₁ R₁ hγ₁ hpr₁
  have z₂:=selector_pair_zero h.1 J q p q₁ v₂ v₁ hq hq₁' hv₂₁ x f e hef.symm hfJ heJ hbank hout hV₂ hV₁ P₂ R₂ hγ₂ hpr₂
  have z₃:=selector_pair_zero h.1 J q p q₂ v₃ v₄ hq hq₂' hv₃₄ x g k hgk hgJ hkJ hbank hout hV₃ hV₄ P₃ R₃ hγ₃ hpr₃
  have z₄:=selector_pair_zero h.1 J q p q₂ v₄ v₃ hq hq₂' hv₄₃ x k g hgk.symm hkJ hgJ hbank hout hV₄ hV₃ P₄ R₄ hγ₄ hpr₄
  have hout':∀i∉G,i≠x→T.alpha (Matrix.vecMulVec q p) i=0:=by
    intro i hi hix
    by_cases hj:i∈J
    · rw [hset] at hj
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with (hG|(rfl|rfl))|(rfl|rfl)
      · exact False.elim (hi hG)
      · exact z₁
      · exact z₂
      · exact z₃
      · exact z₄
    · exact hout i hj hix
  have hA:=selector_support_is_atom h hI G q p hq hp x hbank (by dsimp [p];rw [hα];exact one_ne_zero) hout'
    (B_single_individual_probes h.1 t b ht hb G hG hG3)
  exact hcover _ hA.1 hA.2
end M3Graph

#print axioms M3Graph.exact_seven_one_extra
#print axioms M3Graph.exact_seven_four_extras
