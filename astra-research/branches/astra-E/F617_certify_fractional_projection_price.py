#!/usr/bin/env python3
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import json
from F616_fractional_projection_cut_saturated import build,kat,reach,Wt,coords,marker
P=Path(__file__).parent
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def scale(x,t):return(x[0]*t,x[1]*t)
def sub(x,y):return(x[0]-y[0],x[1]-y[1])
def nn(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<0 and b<=0:return False
    return a*a>=11*b*b if a>=0 else a*a<=11*b*b
def f(x):return float(x[0])+float(x[1])*11**.5
def z(x):return ['%s'%u for u in x]
def target(q):
    a,b=Wt[tuple(15^((q>>(2-i)&1)<<p) for i,p in enumerate(marker))]
    return 3*a+11*b,a+3*b
def fallback(q,h,tar):
    # A sole previous mark on axes disjoint from all lookahead controls.
    assert q.bit_count()==1
    x,y,z0=[h>>t&1 for t in (2,1,0)];c=(2*x+y,2*y+z0,2*z0+x)
    assert c[2-(q.bit_length()-1)]==0
    M=tuple(m&~u for m,u in zip(marker,c))
    R=[]
    for t in range(8):
        s=t|q
        R.append(sum(all(not(s>>(2-g)&1) or p[g]!=M[g] for g in range(3)) for p in coords))
    assert R[0]==6 and R[q^7] in (2,3) and all(R[t]==4 for t in range(1,8) if not q&t and t.bit_count()==1)
    C=[j for j in range(8) if not q&j]
    bins=[(j,[k for k in C if not j&k]) for j in C]
    W={j:Wt[tuple(15^((j>>(2-i)&1)<<m) for i,m in enumerate(marker))] for j in C}
    ans=[]
    def dfs(acc,cost):
        i=len(acc)
        if any(sum(acc.get(k,7) for k in S)<R[j] for j,S in bins):return
        if i==len(C):ans.append(dict(acc));return
        for n in range( (2 if C[i].bit_count()==2 else 8) ):
            v=add(cost,scale(W[C[i]],n))
            if nn(sub(v,tar)):break
            acc[C[i]]=n;dfs(dict(acc),v)
    dfs({},(0,0))
    assert not ans,(q,h,ans)
    return dict(method='single restricted leg exact merged histogram',marker=M,budgets=R)
def exact(q,h,I):
    F,gh=reach(h,q)
    C=[(tuple(m),tuple(w)) for m,w in I['weight_rows']]
    J=[(tuple(m),v,x) for m,v,x in I['basic']]
    assert all(v==kat(m,None) and not any(all(m[g]>>a[g]&1 for g in range(3)) for a in gh) for m,v,x in J)
    n=len(J); piv={}
    def row(c):return [Q(int(all(a&b for a,b in zip(c,m)))) for m,v,x in J]
    for c,w0 in C:
        r=row(c)
        if abs(sum(float(k)*tx[2] for k,tx in zip(r,J))-f(w0))>1e-8:continue
        w=tuple(map(Q,w0))
        for k in range(n):
            if r[k] and k in piv:
                d=r[k];s,u=piv[k]
                r=[x-d*t for x,t in zip(r,s)];w=sub(w,scale(u,d))
        if not any(r):
            assert w==(0,0)
            continue
        k=next(i for i,v in enumerate(r) if v);d=1/r[k]
        piv[k]=([d*x for x in r],scale(w,d))
    assert len(piv)==n
    x=[None]*n
    for i in range(n-1,-1,-1):
        a,b=piv[i]
        for j in range(i+1,n):
            if a[j]:b=sub(b,scale(x[j],a[j]))
        assert nn(b);x[i]=b
    for c,w in C:
        for i,k in enumerate(row(c)):
            if k:w=sub(w,scale(x[i],k))
        assert nn(w),(q,h,c,w)
    total=(0,0)
    for (m,v,_),b in zip(J,x):total=add(total,scale(b,v))
    assert nn(sub(total,target(q)))
    return dict(method='exact fractional projection packing',price=z(total),target=z(target(q)),
                ghost=sorted(gh),constraints=len(C),
                pos=[[list(m),v,z(b)] for (m,v,_),b in zip(J,x) if b!=(0,0)])
out={}
for q,h in product(range(1,8),range(8)):
    I=build(h,q)
    tar=target(q)
    if I['price']<f(tar)-1e-8:
        ans=fallback(q,h,tar)
    else:
        ans=exact(q,h,I)
    out[f'{q}:{h}']=ans
    print(q,h,ans['method'],ans.get('price','-'),flush=True)
(P/'F617_FRACTIONAL_PROJECTION_CERTIFICATES_QSQRT11.json').write_text(json.dumps(out,indent=1)+'\n')
