import BMixedMatrixPack


/- SOURCE R09MixedBDE.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
private theorem mixedCancel {x y k:K} (hk:k≠0) (h:x*k=y*k):x=y:=by
  apply mul_left_cancel₀ hk
  simpa [mul_comm] using h

theorem mixedB_DE_both (p q a b c d e f:K) (h:(mixedMatrixB p q a b c d e f).rank≤2)
    (hD:d-e≠0) (hE:q*e-f≠0): a=0∧b=0∧c=0∧e=0∧f=(q-1)*d:=by
  have hspan:=mixedB_span p q a b c d e f h (Or.inl hD)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  have h50:q*b-c=t*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix] using h5 0
  have h53:-a+b=t*(-(d-e)):=by simpa [mixedMatrixB,zeroMatrix] using h5 3
  have h52:q*b=u*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix] using h5 2
  have h55:b=u*(-(d-e)):=by simpa [mixedMatrixB,zeroMatrix] using h5 5
  have h20:0=k*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix] using h2 0
  have hk:k=0:=mixedCancel hE (by simpa using h20.symm)
  have h22:q*b=v*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix] using h2 2
  have h25:-a+b=v*(-(d-e)):=by simpa [mixedMatrixB,zeroMatrix] using h2 5
  have hv:v=u:=mixedCancel hE (by linear_combination h52-h22)
  have ha:a=0:=by linear_combination -h25+h55+(d-e)*hv
  have ht:t=u:=mixedCancel hD (by linear_combination h53-h55+ha)
  have hc:c=0:=by linear_combination h52-h50-(q*e-f)*ht
  have h21:(-p+1-q)*b+p*c-e+f-(q-1)*((p-1)*a+d)=v*(-(q*e-f))+k*(-(q*e-f)):=by
    have hh:=h2 (1:Fin 6);simp [mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh;linear_combination hh
  have h51:-(p-1+q)*b+p*c-e+f-(q-1)*((p-1)*a+d)=u*(-(q*e-f))+t*(-(q*e-f)):=by
    have hh:=h5 (1:Fin 6);simp [mixedMatrixB,zeroMatrix, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh;linear_combination hh
  have ht0:t=0:=mixedCancel hE (by linear_combination h51-h21+(q*e-f)*hv+(q*e-f)*hk)
  have hu:u=0:=ht.symm.trans ht0
  have hb:b=0:=by simpa [hu] using h55
  have h42:0=m*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix,hb] using h4 2
  have hm:m=0:=mixedCancel hE (by simpa using h42.symm)
  have h40:-(q*e-f)=n*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix,hb,hc] using h4 0
  have hn:n= -1:=mixedCancel hE (by linear_combination -h40)
  have h44:-d= -(d-e):=by simpa [mixedMatrixB,zeroMatrix,hm,hn,ha,hb] using h4 4
  have he:e=0:=by linear_combination -h44
  have hf:f=(q-1)*d:=by linear_combination h51+(p-1+q)*hb-p*hc+he+(q-1)*(p-1)*ha-(q*e-f)*hu-(q*e-f)*ht0
  exact ⟨ha,hb,hc,he,hf⟩

theorem mixedB_D_only (p q a b c d e f:K) (hq:q≠0) (hq1:q≠1)
    (h:(mixedMatrixB p q a b c d e f).rank≤2) (hD:d-e≠0) (hE:q*e-f=0):
    b=0∧c=0∧d=-(p-1)*a∧e=0∧f=0:=by
  have hspan:=mixedB_span p q a b c d e f h (Or.inl hD)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨m,n,h4⟩:=hspan 4
  have h52:q*b=0:=by simpa [mixedMatrixB,zeroMatrix,hE] using h5 2
  have hb:=(mul_eq_zero.mp h52).resolve_left hq
  have hc:c=0:=by have hh:=h5 (0:Fin 6);simp [mixedMatrixB,zeroMatrix,hE,hb] at hh;exact hh
  have hm0:0=m*(-(d-e)):=by simpa [mixedMatrixB,zeroMatrix,hb] using h4 5
  have hm:m=0:=mixedCancel (neg_ne_zero.mpr hD) (by simpa using hm0.symm)
  have h43:p*a+(d-e)=n*(-(d-e)):=by simpa [mixedMatrixB,zeroMatrix,hb] using h4 3
  have h44:-p*a-d=n*(d-e):=by simpa [mixedMatrixB,zeroMatrix,hb,hm] using h4 4
  have he:e=0:=by linear_combination -h43-h44
  have hf:f=0:=by linear_combination q*he-hE
  have hh:-(q-1)*((p-1)*a+d)=0:=by simpa [mixedMatrixB,zeroMatrix,hb,hc,he,hf] using h5 1
  have hd:(p-1)*a+d=0:=(mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hq1))
  exact ⟨hb,hc,by linear_combination hd,he,hf⟩

theorem mixedB_E_only (p q a b c d e f:K)
    (h:(mixedMatrixB p q a b c d e f).rank≤2) (hD:d-e=0) (hE:q*e-f≠0):False:=by
  have hspan:=mixedB_span p q a b c d e f h (Or.inr hE)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  have hb:b=0:=by simpa [mixedMatrixB,zeroMatrix,hD] using h5 5
  have ha:a=0:=by have hh:=h5 (3:Fin 6);simp [mixedMatrixB,zeroMatrix,hD,hb] at hh;exact hh
  have h52:0=u*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix,hb] using h5 2
  have hu:u=0:=mixedCancel hE (by simpa using h52.symm)
  have h22:0=v*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix,hb] using h2 2
  have hv:v=0:=mixedCancel hE (by simpa using h22.symm)
  have h20:0=k*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix] using h2 0
  have hk:k=0:=mixedCancel hE (by simpa using h20.symm)
  have h50:-c=t*(q*e-f):=by simpa [mixedMatrixB,zeroMatrix,hb] using h5 0
  have h51:p*c-e+f-(q-1)*d=t*(-(q*e-f)):=by have hh:=h5 (1:Fin 6);simp [mixedMatrixB,zeroMatrix,hb,ha,hu, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh;linear_combination hh
  have h21:p*c-e+f-(q-1)*d=0:=by have hh:=h2 (1:Fin 6);simp [mixedMatrixB,zeroMatrix,hb,ha,hv,hk, -mul_eq_zero, -mul_self_eq_zero_iff, -pow_eq_zero_iff, -pow_eq_zero_iff'] at hh;linear_combination hh
  have hc:c=0:=by linear_combination h21-h51-h50
  have hd0:-d=0:=by simpa [mixedMatrixB,zeroMatrix,ha,hb,hD] using h4 4
  have hd:d=0:=by linear_combination -hd0
  have he:e=0:=by linear_combination hd-hD
  have hf:f=0:=by linear_combination h21-p*hc+he+(q-1)*hd
  exact hE (by simp [he,hf])
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedB_DE_both
#print axioms M3Graph.R09Loc.mixedB_D_only
#print axioms M3Graph.R09Loc.mixedB_E_only
