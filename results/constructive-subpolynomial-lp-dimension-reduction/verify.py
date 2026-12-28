#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
import json
from collections import Counter
C=Counter()
def eq(a,b,k):
    assert a==b,(k,a,b); C[k]+=1
def le(a,b,k):
    assert a<=b,(k,a,b); C[k]+=1
def tr(A): return [list(z) for z in zip(*A)]
def mm(A,B):
    Bt=tr(B); return [[sum((x*y for x,y in zip(a,b)),F(0)) for b in Bt] for a in A]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B): return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(A,s): return [[s*x for x in a] for a in A]
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def diag(d): return [[x if i==j else F(0) for j in range(len(d))] for i,x in enumerate(d)]
def zero(n,m): return [[F(0) for j in range(m)] for i in range(n)]
def same(A,B,k):
    for a,b in zip(A,B):
        for x,y in zip(a,b): eq(x,y,k)
def inv(A):
    n=len(A); M=[a+b for a,b in zip([r[:] for r in A],eye(n))]
    for i in range(n):
        j=next(j for j in range(i,n) if M[j][i]); M[i],M[j]=M[j],M[i]
        v=M[i][i]; M[i]=[x/v for x in M[i]]
        for j in range(n):
            if i!=j:
                v=M[j][i]; M[j]=[x-v*y for x,y in zip(M[j],M[i])]
    return [a[n:] for a in M]
def avg(bank):
    ans=zero(len(bank[0]),len(bank[0][0]))
    for B in bank: ans=add(ans,B)
    return sc(ans,F(1,len(bank)))
def matvec(A,x): return [sum((a*b for a,b in zip(row,x)),F(0)) for row in A]
def gram(P,D): return mm(tr(P),mm(D,P))
def dyad_round(x,k):
    return F((x*(1<<k)+F(1,2)).__floor__(),1<<k)
def projection(A,sigma):
    D=diag(sigma); At=tr(A); U=inv(mm(At,mm(D,A)))
    return mm(A,mm(U,mm(At,D)))
for n in (3,4,5):
  E=list(combinations(range(n),2)); N=len(E); I=eye(N)
  for pattern in range(2):
    delta=[F(1+(j-i)**2+(pattern*i),1+((i+j+pattern)%3)) for i,j in E]
    A=[[F((i==h)-(j==h))/dd for h in range(n-1)] for (i,j),dd in zip(E,delta)]
    raw=[F((e+1)**(1+pattern)) if (e%3 or pattern==0) else F(0) for e in range(N)]
    lam=[x/sum(raw) for x in raw]; Dl=diag(lam); wt=[F(1)]*N; Pbank=[];Qbank=[];Sig=[];Rbank=[]
    L0=4*(2*n).bit_length(); T1=N*(2*N).bit_length()
    k=(20*N).bit_length()
    for t in range(T1):
      q=[x/sum(wt) for x in wt]
      sigma=[a/2+b/4+F(1,4*N) for a,b in zip(lam,q)]; Ds=diag(sigma)
      P=projection(A,sigma); Q=sub(I,P); Pbank.append(P);Qbank.append(Q);Sig.append(Ds)
      same(mm(P,A),A,'literal_P_fixes_gradient')
      same(mm(P,P),P,'literal_projection_idempotent')
      same(mm(tr(P),Ds),mm(Ds,P),'actual_weighted_symmetry')
      # Both dual inequalities are witnessed by concrete Gram decompositions.
      for X,Y in ((P,Q),(Q,P)):
        lhs=sub(sc(Ds,2),gram(X,Dl))
        rhs=add(sc(gram(Y,Ds),2),gram(X,sub(sc(Ds,2),Dl)))
        same(lhs,rhs,'quadratic_domination_gram_cells')
      R=[sum(abs(x) for x in row) for row in P]; Rbank.append(R)
      r=[x*x/F(4*N*L0**2) for x in R]
      le(sum(x*a for x,a in zip(r,q)),F(1,N),'localization_q_bound_actual')
      rh=[dyad_round(x,k) for x in r]
      for x,y in zip(r,rh): le(abs(x-y),F(1,10*N),'dyadic_payoff_guard')
      old=sum(wt); wt=[w*(1+x) for w,x in zip(wt,rh)]
      eq(sum(wt)/old,1+sum(x*a for x,a in zip(rh,q)),'inner_weight_potential')
    P=avg(Pbank);Q=sub(I,P);Dbar=avg(Sig)
    same(mm(P,A),A,'mixture_fixes_gradient');same(mm(P,P),P,'mixture_is_projection')
    for X,bank in ((P,Pbank),(Q,Qbank)):
      lhs=sub(avg([gram(Y,Dl) for Y in bank]),gram(X,Dl))
      rhs=avg([gram(sub(Y,X),Dl) for Y in bank])
      same(lhs,rhs,'jensen_gram_cells')
      for h in ([F(((i+2)*(j+1))%5-2) for i in range(N)] for j in range(9)):
        y=matvec(X,h)
        le(sum(a*x*x for a,x in zip(lam,y)),2*sum(Dbar[i][i]*x*x for i,x in enumerate(h)),'actual_mixed_L2_both')
    for e in range(N):
      a=sum(abs(x) for x in P[e]); le(a*a,sum(v[e]**2 for v in Rbank)/T1,'row_jensen');le(a,F(8*L0),'row_cap')
    # Exact grounded labels give the full literal normalized gradient, not separately rounded edges.
    for j in range(10):
      h=[F(((i+1)*(j+2))%7-3,3) for i in range(N)]
      f=matvec(P,h); z=[F(0)]*n
      for e,(i,l) in enumerate(E):
        if l==n-1:z[i]=delta[e]*f[e]
      for e,(i,l) in enumerate(E):eq((z[i]-z[l])/delta[e],f[e],'physical_reconstructed_edge')
    # Second game with actual p=4 gradient values and exact dyadic updates.
    labels=[[F((((i+1)*(j+2))%5)-2,2) for i in range(n)] for j in range(7)]
    # Rational power values; a deliberately arbitrary finite bank, not a purported good oracle.
    signed=[(e,s) for e in range(N) for s in (-1,1)]; w=[F(1)]*len(signed); cum=[F(0)]*len(signed)
    B=F(100000); b=F(3,2);rho=F(1,16); hist=[]
    for z in labels:
      v=[((z[i]-z[j])/dd)**4 for (i,j),dd in zip(E,delta)];hist.append(v)
      loss=[F(s)*(v[e]-b)/B for e,s in signed];lh=[dyad_round(x,20) for x in loss]
      q=[a/sum(w) for a in w]; old=sum(w)
      for j,x in enumerate(loss): le(abs(lh[j]-x),F(1,1<<20),'outer_dyadic_loss_guard'); cum[j]+=x
      w=[a*(1+rho*x) for a,x in zip(w,lh)]
      eq(sum(w)/old,1+rho*sum(a*x for a,x in zip(q,lh)),'outer_actual_weight_update')
    for j,(e,s) in enumerate(signed):eq(cum[j],F(s)*(sum(v[e] for v in hist)-len(hist)*b)/B,'outer_actual_pair_moment')
# Poisson intensity, inverse CDF and ramp multiplicities: exact rational coefficients for p=4.
for tau,R in product((F(1,4),F(1,2),F(1)),(F(2),F(4),F(8))):
  tot=tau**-4-R**-4
  for G in (F(1,3),F(2,7),F(1),F(3,2)):
    eq((tau/G)**-4-(R/G)**-4,G**4*tot,'literal_intensity_change_of_variable')
    ts=[tau+(R-tau)*F(j,16) for j in range(17)]
    for w in ts:
      U=(tau**-4-w**-4)/tot;le(F(0),U,'cdf_lower');le(U,F(1),'cdf_upper')
      eq(w**-4,(1-U)*tau**-4+U*R**-4,'literal_inverse_cdf')
for ell in range(1,15):
  m=[]
  for j in range(2*ell-1):
    x=F(3,2)*(2**j);m.append(sum(F(2**k)<x<=2**(k+ell) for k in range(ell)))
  eq(m,list(range(1,ell+1))+list(range(ell-1,0,-1)),'literal_ramp_multiplicity')
  eq(sum(x**4 for x in m),ell**4+2*sum(x**4 for x in range(1,ell)),'ramp_fourth_energy_coefficient')
# Exact interval control of one-Poisson/Bernoulli TV bound, from alternating exp series.
for a in [F(i,64) for i in range(1,65)]:
  e_lo=sum((-a)**j/F(factorial(j)) for j in range(18));e_hi=e_lo+a**18/F(factorial(18))
  le(1-a,e_lo,'poisson_zero_lower_guard');le(e_hi,1-a+a*a/2,'poisson_zero_upper_guard')
  # Bernoulli has only masses 0,1. Poisson(1) mass at 1 is <a, so TV = a-a*exp(-a).
  le(a-a*e_lo,a*a,'one_poisson_bernoulli_tv')
print(json.dumps({'status':'PASS','checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
