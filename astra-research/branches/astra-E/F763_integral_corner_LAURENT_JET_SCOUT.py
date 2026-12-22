#!/usr/bin/env python3
"""Exact finite-field jet term eliminations after a moving rank-one-corner restriction."""
from F761_integral_corner_scout import X13
from collections import defaultdict
from itertools import product,combinations
import json

def add(A,B,c,p,s=0):
    for (i,e),v in B.items():
        key=(i,e+s);a=(A.get(key,0)+c*v)%p
        if a:A[key]=a
        else:A.pop(key,None)
def mod(F,p):return {k:int(v)%p for k,v in F.items() if int(v)%p}
def val(F):return min(e for i,e in F) if F else 999
def invpoly(L,i,p,N):
    g={e:v for (j,e),v in L.items() if j==i}; a=pow(g[0],-1,p)
    out=[a]
    for e in range(1,N+1):out.append((-a*sum(g.get(i,0)*out[e-i] for i in range(1,e+1)))%p)
    return out
def crop(X,q,L,piv,p):
    N=12
    inv=invpoly(L,piv,p,N)
    other={(i,e):v for (i,e),v in L.items() if i!=piv}
    sub={}
    for e,c in enumerate(inv):
        if c:add(sub,other,-c,p,e)
    T=[]
    for term in X:
        F=term[q];G={(i,e):v for (i,e),v in F.items() if i!=piv}
        for (i,e),v in F.items():
            if i==piv:add(G,sub,v,p,e)
        if G:
            t=term[:q]+[G]+term[q+1:]
            if not dead(t):T.append(t)
    return T
def rt1(L,p):
    f={i:v for (i,e),v in L.items() if e==0}
    return bool(f) and all((f.get(a,0)*f.get(b+1,0)-f.get(a+1,0)*f.get(b,0))%p==0 for a,b in combinations([11,21,31,41],2))
def dead(t):
    return sum(map(val,t))>0
def ppair(B,C,L,p):
    out={}
    for ((i,e),x),((j,f),y) in product(B.items(),C.items()):
        if e+f>L:continue
        k=(e+f,i,j);v=(out.get(k,0)+x*y)%p
        if v:out[k]=v
        else:out.pop(k,None)
    return out

def solve(cols,rhs,p):
    base={}
    def plus(u,v,c):
        for k,b in v.items():
            a=(u.get(k,0)+c*b)%p
            if a:u[k]=a
            else:u.pop(k,None)
    for j,c in enumerate(cols):
        w=c.copy();cmd={j:1}
        while w:
            i=min(w);v=w[i]
            if i not in base:
                z=pow(v,-1,p)
                base[i]=({i:v*z%p for i,v in w.items()},{i:v*z%p for i,v in cmd.items()})
                break
            ww,cc=base[i]; plus(w,ww,-v);plus(cmd,cc,-v)
    target=rhs.copy(); out={}
    while target:
        i=min(target);v=target[i]
        if i not in base:return None
        w,cmd=base[i];plus(target,w,-v);plus(out,cmd,v)
    return out

def shifted(F,e):return {(i,z+e):v for (i,z),v in F.items()}

def eliminations(X,p,s=0):
 for q in range(3):
    R=[]; pair=[i for i in range(3) if q!=i]
    for t in X:
        F=t[q];B,C=(t[i] for i in pair); e,f=val(B),val(C)
        R.append((shifted(F,e+f),shifted(B,-e),shifted(C,-f)))
    cutoff=max(-val(F)+s for F,B,C in R)
    P=[ppair(B,C,cutoff,p) for F,B,C in R]
    for k,t in enumerate(R):
      L=-val(t[0])+s;rhs={(i+s,j,u):x for (i,j,u),x in P[k].items() if i+s<=L}
      ops=[(j,d) for j in range(len(X)) if j!=k for d in range(L+1)]
      cols=[{(i+d,u,v):a for (i,u,v),a in P[j].items() if i+d<=L} for j,d in ops]
      sol=solve(cols,rhs,p)
      if sol is None:continue
      Y=[None]*len(X)
      for j,(A,B,C) in enumerate(R):
        if j==k:continue
        f=A.copy()
        for ix,w in sol.items():
            if ops[ix][0]==j:add(f,t[0],w,p,ops[ix][1]-s)
        term=[None]*3;term[q]=f;term[pair[0]]=B;term[pair[1]]=C
        if not dead(term):Y[j]=term
      yield [z for z in Y if z],(q,k,s,[(ops[ix],x) for ix,x in sol.items()])

def brent(X,p):
 out=defaultdict(int)
 for A,B,C in X:
    for ((i,e),x),((j,f),y),((k,g),z) in product(A.items(),B.items(),C.items()):
        if e+f+g<=0:
            kk=(i,j,k,e+f+g);out[kk]=(out[kk]+x*y*z)%p
 return {k:x for k,x in out.items() if x}

def search(p):
 X=[[mod(F,p) for F in t] for t in X13]
 cand=[];best=(999,None)
 for q in (0,2):
    Fs=[t[q] for t in X]+[{(i,0):1} for i in [11,12,21,22,31,32,41,42]]
    poses=set()
    for F in Fs:
        a=val(F);h=shifted(F,-a)
        for t in range(5):
            L={k:v for k,v in h.items() if k[1]<=t}
            z=tuple(sorted(L.items()))
            if z in poses or not rt1(L,p):continue
            poses.add(z)
            for i,e in L:
                if e:continue
                Y=crop(X,q,L,i,p)
                cand.append((Y,(q,L,i)))
 for Y,spec in cand:
    if len(Y)<best[0]:best=(len(Y),spec)
 states=0
 for Y,spec in cand:
    for n in (0,1):
     ee=list(eliminations(Y,p,n))
     for Z,move in ee:
        if len(Z)<best[0]:
            assert brent(Y,p)==brent(Z,p)
            best=(len(Z),(spec,move))
        if len(Z)<=11:
            assert brent(Y,p)==brent(Z,p)
            return {'p':p,'terms':len(Z),'mask':str(spec),'move':str(move),'trials':len(cand),'more':states}
        if len(Z)<=12:
         states+=1
         for W,move2 in eliminations(Z,p,0):
            if len(W)<=11:
                assert brent(Y,p)==brent(W,p)
                return {'p':p,'terms':len(W),'mask':str(spec),'move':str([move,move2]),'trials':len(cand),'more':states}
 return {'p':p,'terms':best[0],'best':str(best[1]),'trials':len(cand),'more':states}

if __name__=='__main__':
    for p in (2,3,5,7,101):print(json.dumps(search(p)),flush=True)
