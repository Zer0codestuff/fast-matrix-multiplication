import BMixedMatrixPack


/- SOURCE R09MixedCDE.lean -/
namespace M3Graph.R09Loc
open scoped Matrix
variable {K:Type*} [Field K]
private theorem cCancel {x y k:K} (hk:k≠0) (h:x*k=y*k):x=y:=by
  apply mul_left_cancel₀ hk
  simpa [mul_comm] using h

/-- The nonzero D,E rank-two case is the L' line. -/
theorem mixedC_DE_both (p r a b c d e f:K) (hp1:p≠1) (hr:r≠0)
    (h:(mixedMatrixC p r a b c d e f).rank≤2) (hD:d-e≠0) (hE:e-f≠0):
    c=0∧d=-(p-1)*a∧e=-(p-1)*b∧f=0:=by
  have hspan:=mixedC_span p r a b c d e f hr h (Or.inl hD)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  have h50:b-c=t*(e-f):=by simpa [mixedMatrixC,zeroMatrix] using h5 0
  have h53:-a+b=t*(-(d-e)):=by simpa [mixedMatrixC,zeroMatrix] using h5 3
  have h20:0=k*(e-f):=by simpa [mixedMatrixC,zeroMatrix] using h2 0
  have hk:k=0:=cCancel hE (by simpa using h20.symm)
  have h21:-p*r*b+p*r*c-r*e+r*f=v*(-r*(e-f)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 1
  have hv:v=p*t+1:=cCancel (mul_ne_zero hr hE) (by linear_combination h21+r*p*h50)
  have h24:r*(a-b)=v*(r*(d-e)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 4
  have hvt:v=t:=cCancel (mul_ne_zero hr hD) (by linear_combination -h24-r*h53)
  have h51:-p*b+p*c-e+f=u*(-r*(e-f))+t*(-(e-f)):=by simpa [mixedMatrixC,zeroMatrix] using h5 1
  have h54:a-b=u*(r*(d-e))+t*(d-e):=by simpa [mixedMatrixC,zeroMatrix] using h5 4
  have hu:u=0:=cCancel (mul_ne_zero hr hD) (by linear_combination -h54-h53)
  have ht:(p-1)*t= -1:=by linear_combination hvt-hv
  have h22:r*b=v*(e-f+(r-1)*(-(p-1)*b)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 2
  have heE:e-f=-(p-1)*b:=by
    rw [hvt] at h22
    linear_combination (p-1)*h22+(e-f+(r-1)*(-(p-1)*b))*ht
  have hc:c=0:=by linear_combination -h50-t*heE+b*ht
  have ha:(p-1)*a=(p-1)*b-(d-e):=by linear_combination -(p-1)*h53+(d-e)*ht
  have h40:-p*b+p*c-(e-f)=n*(e-f):=by simpa [mixedMatrixC,zeroMatrix] using h4 0
  have hn:n= -v:=cCancel hE (by linear_combination -h40-p*h50+(e-f)*hv)
  have h41:p*b-p*c+e-f=m*(-r*(e-f))+n*(-(e-f)):=by simpa [mixedMatrixC,zeroMatrix] using h4 1
  have hm:m=0:=cCancel (mul_ne_zero hr hE) (by linear_combination h41-p*h50-(e-f)*hn+(e-f)*hv)
  have h44:-p*a+b-d=m*(r*(d-e))+n*(d-e):=by simpa [mixedMatrixC,zeroMatrix] using h4 4
  have he:e=-(p-1)*b:=by linear_combination -h44-ha+h53-r*(d-e)*hm-(d-e)*hn+(d-e)*hvt
  have hf:f=0:=by linear_combination he-heE
  have hd:d=-(p-1)*a:=by linear_combination ha+he
  exact ⟨hc,hd,he,hf⟩

/-- In the D-only case the R pencil survives. -/
theorem mixedC_D_only (p r a b c d e f:K) (hp1:p≠1) (hr:r≠0)
    (h:(mixedMatrixC p r a b c d e f).rank≤2) (hD:d-e≠0) (hE:e-f=0):
    b=0∧c=0∧e=0∧f=0:=by
  have hspan:=mixedC_span p r a b c d e f hr h (Or.inl hD)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  have h23:0=k*(-(d-e)):=by simpa [mixedMatrixC,zeroMatrix] using h2 3
  have hk:k=0:=cCancel (neg_ne_zero.mpr hD) (by simpa using h23.symm)
  have h50:b-c=0:=by simpa [mixedMatrixC,zeroMatrix,hE] using h5 0
  have hc:c=b:=(sub_eq_zero.mp h50).symm
  have h53:-a+b=t*(-(d-e)):=by simpa [mixedMatrixC,zeroMatrix] using h5 3
  have h24:r*(a-b)=v*(r*(d-e)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 4
  have hv:v=t:=cCancel (mul_ne_zero hr hD) (by linear_combination -h24-r*h53)
  have h54:a-b=u*(r*(d-e))+t*(d-e):=by simpa [mixedMatrixC,zeroMatrix] using h5 4
  have hu:u=0:=cCancel (mul_ne_zero hr hD) (by linear_combination -h54-h53)
  have h52:b=t*(-(p-1)*b):=by simpa [mixedMatrixC,zeroMatrix,hu] using h5 2
  have h22:r*b=v*(e-f+(r-1)*(-(p-1)*b)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 2
  have hb:b=0:=by
    linear_combination h22-(r-1)*h52-(r-1)*(p-1)*b*hv+v*hE
  have hc0:c=0:=hc.trans hb
  have h45:0=m*(-(d-e)):=by simpa [mixedMatrixC,zeroMatrix,hb] using h4 5
  have hm:m=0:=cCancel (neg_ne_zero.mpr hD) (by simpa using h45.symm)
  have h43:p*a+(d-e)=n*(-(d-e)):=by simpa [mixedMatrixC,zeroMatrix,hb] using h4 3
  have h44:-p*a-d=n*(d-e):=by simpa [mixedMatrixC,zeroMatrix,hb,hm] using h4 4
  have he:e=0:=by linear_combination -h43-h44
  have hf:f=0:=by linear_combination he-hE
  exact ⟨hb,hc0,he,hf⟩

/-- With E nonzero and D zero the surviving rank-two tests also lie L'. -/
theorem mixedC_E_only (p r a b c d e f:K) (hp:p≠0) (hp1:p≠1) (hr:r≠0) (hr1:r≠1)
    (h:(mixedMatrixC p r a b c d e f).rank≤2) (hD:d-e=0) (hE:e-f≠0):
    c=0∧d=-(p-1)*a∧e=-(p-1)*b∧f=0:=by
  have hspan:=mixedC_span p r a b c d e f hr h (Or.inr hE)
  obtain ⟨u,t,h5⟩:=hspan 5
  obtain ⟨v,k,h2⟩:=hspan 2
  obtain ⟨m,n,h4⟩:=hspan 4
  have ha:a=b:=by have hh:=h5 (3:Fin 6);simp [mixedMatrixC,zeroMatrix,hD] at hh;linear_combination -hh
  have h50:b-c=t*(e-f):=by simpa [mixedMatrixC,zeroMatrix] using h5 0
  have h20:0=k*(e-f):=by simpa [mixedMatrixC,zeroMatrix] using h2 0
  have hk:k=0:=cCancel hE (by simpa using h20.symm)
  have h21:-p*r*b+p*r*c-r*e+r*f=v*(-r*(e-f)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 1
  have hv:v=p*t+1:=cCancel (mul_ne_zero hr hE) (by linear_combination h21+r*p*h50)
  have h51:-p*b+p*c-e+f=u*(-r*(e-f))+t*(-(e-f)):=by simpa [mixedMatrixC,zeroMatrix] using h5 1
  have hvu:v=r*u+t:=cCancel hE (by linear_combination (e-f)*hv-h51-p*h50)
  have h25:-a+r*b=v*(-(d-e)+(r-1)*(-(p-1)*b)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 5
  have h22:r*b=v*(e-f+(r-1)*(-(p-1)*b)):=by simpa [mixedMatrixC,zeroMatrix,hk] using h2 2
  have hb:b≠0:=by
    intro hb
    have h52:0=u*(e-f):=by simpa [mixedMatrixC,zeroMatrix,hb] using h5 2
    have hu:u=0:=cCancel hE (by simpa using h52.symm)
    have hvt:v=t:=by linear_combination hvu+r*hu
    have hv0:v=0:=cCancel hE (by linear_combination r*hb-h22+v*(r-1)*(p-1)*hb)
    have ht0:t=0:=hvt.symm.trans hv0
    have hone:(1:K)=0:=by linear_combination -hv+hv0-p*ht0
    exact one_ne_zero hone
  have hvt:(p-1)*v= -1:=cCancel (mul_ne_zero (sub_ne_zero.mpr hr1) hb) (by linear_combination h25+ha-v*hD)
  have ht:(p-1)*t= -1:=by
    apply mul_left_cancel₀ hp
    linear_combination hvt-(p-1)*hv
  have htv:t=v:=cCancel (sub_ne_zero.mpr hp1) (by linear_combination ht-hvt)
  have hu:u=0:=cCancel hr (by linear_combination -hvu-htv)
  have heE:e-f=-(p-1)*b:=by
    linear_combination (p-1)*h22+(e-f+(r-1)*(-(p-1)*b))*hvt
  have hc:c=0:=by linear_combination -h50-t*heE+b*ht
  have h44:-p*a+b-d=0:=by simpa [mixedMatrixC,zeroMatrix,hD] using h4 4
  have hd:d=-(p-1)*a:=by linear_combination -h44-ha
  have he:e=-(p-1)*b:=by linear_combination hd-(p-1)*ha-hD
  have hf:f=0:=by linear_combination he-heE
  exact ⟨hc,hd,he,hf⟩
end M3Graph.R09Loc
#print axioms M3Graph.R09Loc.mixedC_DE_both
#print axioms M3Graph.R09Loc.mixedC_D_only
#print axioms M3Graph.R09Loc.mixedC_E_only
