import SelectorSupport730
/-! An exact-six exterior selector: two known outside projected held
factors are independent in both banks, and the third is arbitrary.
The two corresponding old shared slots cannot survive if only one
known extra is active. -/
open scoped Matrix BigOperators
namespace M3Low223
open M3Foundation M3Native M3Conductor M3Atoms M3PlaneFilter
variable {K:Type*} [Field K] [IsAlgClosed K]

theorem projected_single_outside730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p t b:Fin 3→K) (j0:Fin 3) (L O:Finset (Fin 21)) (hd:Disjoint L O)
    (X k:Fin 21) (hq:q j0≠0) (hX:T.V X∈pointBank q)
    (hs:∀i∉insert X (L∪O),T.alpha (Matrix.vecMulVec q p) i=0)
    (ht:t≠0) (hb:b≠0) (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=L) (h3:L.card=3)
    (hk:k∈O) (ho:∀i∈O,i≠k→projectedWord730 T q p j0 i=0):
    projectedWord730 T q p j0 k=0:=by
  classical
  by_contra hn
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hn
  obtain ⟨s,hs0⟩:=Function.ne_iff.mp hj
  let f:=projectedWord730 T q p j0
  have hf:f k j s≠0:=hs0
  have hh:=projectedWord730_sum_bank h q p j0 L O hd X hq hX hs j s
  let k':{i // i∈O}:=⟨k,hk⟩
  have he:∑ i:{i // i∈O},f i.val j s•T.W i.val=f k j s•T.W k:=by
    apply Finset.sum_eq_single k'
    · intro i hi hne
      have hh:i.val≠k:=fun he=>hne (Subtype.ext he)
      have hf0:f i.val=0:=ho i.val i.property hh
      rw [hf0,Matrix.zero_apply,zero_smul]
    · simp
  change (∑i:{a // a∈L},f i.val j s•T.W i.val)+(∑i:{a // a∈O},f i.val j s•T.W i.val)=0 at hh
  rw [he] at hh
  have hrel:f k j s•T.W k= -(∑i:{a // a∈L},f i.val j s•T.W i.val):=
    eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hh)
  obtain ⟨hWL,_⟩:=exact_old_W_bank730 h t b ht hb L hL h3
  have hmem:T.W k∈pointBank t:=by
    apply (Submodule.smul_mem_iff _ hf).mp
    rw [hrel]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi=>Submodule.smul_mem _ _ (hWL i.val i.property)))
  have hnot:k∉L:=fun hkL=>(Finset.disjoint_left.mp hd) hkL hk
  have hc:=exact_point_capacity3 h.rotate.rotate (by simp) t ht (insert k L) (by
    intro i hi;rcases Finset.mem_insert.mp hi with rfl|hm
    · exact hmem
    · exact hWL _ hm)
  rw [Finset.card_insert_of_notMem hnot,h3] at hc
  omega

theorem projected_three_outside_relation730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p t:Fin 3→K) (j0 k0:Fin 3) (L:Finset (Fin 21)) (i j k X:Fin 21)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hd:Disjoint L ({i,j,k}:Finset (Fin 21)))
    (hq:q j0≠0) (hX:T.V X∈pointBank q)
    (hs:∀n∉insert X (L∪{i,j,k}),T.alpha (Matrix.vecMulVec q p) n=0)
    (hWL:∀n∈L,T.W n∈pointBank t) (ht:t k0≠0)
    (hLI:LinearIndependent K (![colProj730 t k0 (T.W i),colProj730 t k0 (T.W j)]:Fin 2→Mat3 (K:=K))):
    ∃a b:K,projectedWord730 T q p j0 i=a•projectedWord730 T q p j0 k∧
      projectedWord730 T q p j0 j=b•projectedWord730 T q p j0 k:=by
  classical
  let f:=projectedWord730 T q p j0
  let g:=fun n=>colProj730 t k0 (T.W n)
  apply two_known_projected_terms730 (f i) (f j) (f k) (g i) (g j) (g k) hLI
  intro a b
  have hh:=projectedWord730_sum_bank h q p j0 L {i,j,k} hd X hq hX hs a b
  have hhh:=congrArg (colProj730 t k0) hh
  rw [map_add,map_sum,map_sum,map_zero] at hhh
  simp_rw [map_smul] at hhh
  have he:∑n:{n // n∈L},f n.val a b•g n.val=0:=by
    apply Finset.sum_eq_zero
    intro n hn
    rw [show g n.val=0 from (colProj730_eq_zero t k0 ht (T.W n.val)).mpr (hWL n.val n.property),smul_zero]
  change (∑n:{n // n∈L},f n.val a b•g n.val)+(∑n:{n // n∈({i,j,k}:Finset (Fin 21))},f n.val a b•g n.val)=0 at hhh
  have hhsub:∑n∈({i,j,k}:Finset (Fin 21)),f n a b•g n=∑n:{n // n∈({i,j,k}:Finset (Fin 21))},f n.val a b•g n.val:=
    Finset.sum_subtype _ (fun _=>Iff.rfl) (fun n=>f n a b•g n)
  rw [he,zero_add,←hhsub] at hhh
  rw [Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simp [hjk]),Finset.sum_singleton] at hhh
  simpa [add_assoc] using hhh

theorem projected_three_outside_exclusion730 {T:Tape730 (K:=K)} (h:T.BrentExact)
    (q p t b:Fin 3→K) (j0 k0:Fin 3) (L:Finset (Fin 21))
    (i j k X l1 l2:Fin 21)
    (hij:i≠j) (hik:i≠k) (hjk:j≠k)
    (hl1:l1∈L) (hl2:l2∈L) (hlne:l1≠l2)
    (hd:Disjoint L ({i,j,k}:Finset (Fin 21)))
    (hq:q j0≠0) (hnq:q≠0) (hp:p≠0) (hX:T.V X∈pointBank q)
    (hs:∀n∉insert X (L∪{i,j,k}),T.alpha (Matrix.vecMulVec q p) n=0)
    (ht0:t≠0) (hb:b≠0) (ht:t k0≠0)
    (hL:activeSlice T.rotate.rotate (Matrix.vecMulVec t b)=L) (h3:L.card=3)
    (hVLI:LinearIndependent K (![colProj730 q j0 (T.V i),colProj730 q j0 (T.V j)]:Fin 2→Mat3 (K:=K)))
    (hWLI:LinearIndependent K (![colProj730 t k0 (T.W i),colProj730 t k0 (T.W j)]:Fin 2→Mat3 (K:=K)))
    (hNot1:∀l∈({l1,l2}:Finset (Fin 21)),colProj730 q j0 (T.V l)∉K∙colProj730 q j0 (T.V i))
    (hNot2:∀l∈({l1,l2}:Finset (Fin 21)),colProj730 q j0 (T.V l)∉K∙colProj730 q j0 (T.V j))
    (hNo:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠3):False:=by
  classical
  let O:Finset (Fin 21):={i,j,k}
  let f:=projectedWord730 T q p j0
  let A:=T.alpha (Matrix.vecMulVec q p)
  obtain ⟨hWL,hLI⟩:=exact_old_W_bank730 h t b ht0 hb L hL h3
  obtain ⟨a,b',ha,hb'⟩:=projected_three_outside_relation730 h q p t j0 k0 L i j k X hij hik hjk hd hq hX hs hWL ht hWLI
  change f i=a•f k at ha
  change f j=b'•f k at hb'
  have hnz0:colProj730 q j0 (T.V i)≠0:=hVLI.ne_zero 0
  have hnz1:colProj730 q j0 (T.V j)≠0:=hVLI.ne_zero 1
  have hf0:f i=0↔A i=0:=by change A i•colProj730 q j0 (T.V i)=0↔_;simp [smul_eq_zero,hnz0]
  have hf1:f j=0↔A j=0:=by change A j•colProj730 q j0 (T.V j)=0↔_;simp [smul_eq_zero,hnz1]
  have hlow:3≤(activeSlice T.rotate (Matrix.vecMulVec q p)).card:=rankOne_support_mass h.rotate q p hnq hp
  have h4not:(activeSlice T.rotate (Matrix.vecMulVec q p)).card≠4:=exact_noSupportFour h.rotate (by simp) q p hnq hp
  have hboth: f i=0∨f j=0:=by
    by_contra hneg
    push_neg at hneg
    obtain ⟨hi,hj⟩:=hneg
    have hai:a≠0:=fun hz=>hi (by simpa [hz] using ha)
    have hbj:b'≠0:=fun hz=>hj (by simpa [hz] using hb')
    have hAi:A i≠0:=fun hz=>hi (hf0.mpr hz)
    have hAj:A j≠0:=fun hz=>hj (hf1.mpr hz)
    have he: b'•f i-a•f j=0:=by rw [ha,hb',smul_smul,smul_smul,mul_comm b',sub_self]
    change b'•(A i•colProj730 q j0 (T.V i))-a•(A j•colProj730 q j0 (T.V j))=0 at he
    rw [smul_smul,smul_smul,sub_eq_add_neg,←neg_smul] at he
    have hh:=Fintype.linearIndependent_iff.mp hVLI (![b'*A i,-(a*A j)]:Fin 2→K)
      (by rwa [Fin.sum_univ_two]) 0
    exact mul_ne_zero hbj hAi hh
  have hall:∀l∈({l1,l2}:Finset (Fin 21)),A l=0→True:=fun _ _ _=>True.intro
  have oneCase (m n:Fin 21) (hm:m=i∨m=j) (hn:n=i∨n=j) (hmn:m≠n)
      (hfM:f m≠0) (hfN:f n=0)
      (hVn:colProj730 q j0 (T.V n)≠0)
      (hmScale:∃c:K,c≠0∧f m=c•f k)
      (hNot:∀l∈({l1,l2}:Finset (Fin 21)),colProj730 q j0 (T.V l)∉K∙colProj730 q j0 (T.V m)):False:=by
    obtain ⟨c,hc,hmc⟩:=hmScale
    have hmA:A m≠0:=by intro hz;apply hfM;change A m•colProj730 q j0 (T.V m)=0;rw [hz,zero_smul]
    have hO:∀o∈O,f o∈K∙f m:=by
      intro o ho
      have he:o=m∨o=n∨o=k:=by
        change o∈({i,j,k}:Finset (Fin 21)) at ho
        simp at ho
        aesop
      rcases he with rfl|rfl|rfl
      · exact Submodule.mem_span_singleton_self _
      · rw [hfN];exact Submodule.zero_mem _
      · refine Submodule.mem_span_singleton.mpr ⟨c⁻¹,?_⟩
        rw [hmc,smul_smul,inv_mul_cancel₀ hc,one_smul]
    have hOld:=projected_old_aligned730 h q p j0 L O hd X hq hX hs hLI (f m) hfM hO
    have hkill (l:Fin 21) (hl:l∈({l1,l2}:Finset (Fin 21))):A l=0:=by
      by_contra hnl
      apply hNot l hl
      have hlL:l∈L:=by
        rcases Finset.mem_insert.mp hl with rfl|h
        · exact hl1
        · exact (Finset.mem_singleton.mp h).symm▸hl2
      have hh:=hOld l hlL
      change A l•colProj730 q j0 (T.V l)∈K∙(A m•colProj730 q j0 (T.V m)) at hh
      rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hmA)] at hh
      exact (Submodule.smul_mem_iff _ hnl).mp hh
    have hnA:A n=0:=by
      change A n•colProj730 q j0 (T.V n)=0 at hfN
      exact (smul_eq_zero.mp hfN).resolve_right hVn
    let G:=activeSlice T.rotate (Matrix.vecMulVec q p)
    have hsub:G⊆insert X (insert m (insert k (L\{l1,l2}))) :=by
      intro l hl
      have hA:A l≠0:=by simpa [G,A,activeSlice,MatrixTape.alpha] using hl
      by_cases hX:l=X
      · simp [hX]
      by_cases hL:l∈L
      · have hnot:l∉({l1,l2}:Finset (Fin 21)):=fun hh=>hA (hkill l hh)
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hL,hnot⟩)))
      · have hO':l∈O:=by
          by_contra hn
          exact hA (hs l (by rw [Finset.mem_insert,Finset.mem_union];exact not_or.mpr ⟨hX,not_or.mpr ⟨hL,hn⟩⟩))
        have he:l=m∨l=n∨l=k:=by
          change l∈({i,j,k}:Finset (Fin 21)) at hO'
          simp at hO'
          aesop
        rcases he with rfl|rfl|rfl
        · simp
        · exact False.elim (hA hnA)
        · simp
    have h2:({l1,l2}:Finset (Fin 21)).card=2:=by simp [hlne]
    have hsub':({l1,l2}:Finset (Fin 21))⊆L:=by intro l hl;simp at hl;rcases hl with rfl|rfl <;> assumption
    have hcard:(L\{l1,l2}).card=1:=by rw [Finset.card_sdiff_of_subset hsub',h3,h2]
    have hup: G.card≤4:=by
      have hh:=Finset.card_le_card hsub
      have h1:=Finset.card_insert_le X (insert m (insert k (L\{l1,l2})))
      have h2:=Finset.card_insert_le m (insert k (L\{l1,l2}))
      have h3:=Finset.card_insert_le k (L\{l1,l2})
      change G.card≤4
      omega
    apply hNo
    change G.card=3
    change 3≤G.card at hlow
    change G.card≠4 at h4not
    omega
  rcases hboth with hi|hj
  · by_cases hf:j=i
    · exact False.elim (hij hf.symm)
    by_cases hj:f j=0
    · have hk0:=projected_single_outside730 h q p t b j0 L O hd X k hq hX hs ht0 hb hL h3 (by simp [O])
        (by intro n hn hne;simp [O] at hn;rcases hn with rfl|rfl|rfl <;> first | exact hi | exact hj | contradiction)
      exact projected_all_zero_impossible730 h q p j0 L O hd X hq hnq hp hX hs hLI
        (by intro n hn;simp [O] at hn;rcases hn with rfl|rfl|rfl <;> assumption) hNo
    · exact oneCase j i (Or.inr rfl) (Or.inl rfl) (Ne.symm hij) hj hi hnz0
        ⟨b',fun hz=>hj (by simpa [hz] using hb'),hb'⟩ hNot2
  · by_cases hi:f i=0
    · have hk0:=projected_single_outside730 h q p t b j0 L O hd X k hq hX hs ht0 hb hL h3 (by simp [O])
        (by intro n hn hne;simp [O] at hn;rcases hn with rfl|rfl|rfl <;> first | exact hi | exact hj | contradiction)
      exact projected_all_zero_impossible730 h q p j0 L O hd X hq hnq hp hX hs hLI
        (by intro n hn;simp [O] at hn;rcases hn with rfl|rfl|rfl <;> assumption) hNo
    · exact oneCase i j (Or.inl rfl) (Or.inr rfl) hij hi hj hnz1
        ⟨a,fun hz=>hi (by simpa [hz] using ha),ha⟩ hNot1

#print axioms projected_single_outside730
#print axioms projected_three_outside_relation730
#print axioms projected_three_outside_exclusion730
end M3Low223
