#!/usr/bin/env python3
"""Try a new second-parameter tangent family of the p5-polar X11 chart."""
from F772_bad_prime_fixed_pair_GRASSMANN_repair import *
from random import Random
import sys

p=5
ak=[11,12,13,14,21,22,23,24];bk=[11,12,21,22,31,32,41,42];ck=[11,12,21,22]
wa={i:[-2,-2,1,0][i%10-1] for i in ak}
wb=dict(zip(bk,[2,4,2,4,-1,1,0,2]));wc=dict(zip(ck,[0,-2,0,-2]))
T0=[(i,i%10*10+j,i//10*10+j) for i in ak[1:] for j in (1,2)]
T0=set(T0)
P0={i:[(b,c) for b,c in product(bk,ck) if wa[i]+wb[b]+wc[c]<=0] for i in ak[1:]}
def modq(x):return x.numerator*pow(x.denominator,-1,p)%p
def cap(F,j):
 return {i:modq(c*(25 if j==0 else 1)) for (i,e),c in F.items()}
X=[[cap(F,j) for j,F in enumerate(t)] for t in X11]
mid=[i for i in ak if any(t[0].get(i,0) for t in X)]
outside=[i for i in ak[1:] if i not in mid]
assert mid==[13,23]
rows=[(i,b,c) for i in mid for b,c in P0[i]]
def get(A,j):return A.get(j,0)
def basis(cols,n):
 D={}; K=[]
 for z,h in enumerate(cols):
    h=h.copy();W={z:1}
    while h:
        i=min(h);v=h[i]
        if i not in D:
            iv=pow(v,-1,p);D[i]=({j:a*iv%p for j,a in h.items()},{j:a*iv%p for j,a in W.items()})
            break
        B,C=D[i];add(h,B,-v);add(W,C,-v)
    if not h:K.append(W)
 return D,K
def add(A,B,c):
 for k,b in B.items():
    u=(A.get(k,0)+c*b)%p
    if u:A[k]=u
    else:A.pop(k,None)
def solution(D,A):
 A=A.copy();W={}
 while A:
    i=min(A);v=A[i]
    if i not in D:return None
    B,C=D[i];add(A,B,-v);add(W,C,v)
 return W
def vals(o,q,variable,b,c):
 if q==1:return get(X[o][2],c) if variable==b else 0
 return get(X[o][1],b) if variable==c else 0
def scen(mask,mode):
 cols=[];keys=[]
 for o,(A,B,C) in enumerate(X):
    if not any(get(A,i) for i in mid):continue
    q=1+int(o in mask)
    for j in (bk if q==1 else ck):
        if mode and q==1 and j//10!=3:continue
        v={r:x for r,(i,b,c) in enumerate(rows) if (x:=get(A,i)*vals(o,q,j,b,c)%p)}
        if v:
            cols.append(v);keys.append((o,q,j))
 D,K=basis(cols,len(rows))
 seed=solution(D,{i:1 for i,t in enumerate(rows) if t in T0})
 return seed,K,keys
check0={i:[{r:x for r,(b,c) in enumerate(P0[i]) if (x:=get(B,b)*get(C,c)%p)} for _,B,C in X] for i in outside}
for i in ak[1:]:
 for b,c in P0[i]:assert sum(get(A,i)*get(B,b)*get(C,c) for A,B,C in X)%p==0
def fit(D,keys):
 Y=[[{},{}] for t in X]
 for j,v in D.items():
    o,q,i=keys[j];Y[o][q-1][i]=v
 A=[{i:v for i,v in t[0].items() if v} for t in X]
 A1=[{} for t in X]
 miss=[]
 for i in outside:
    n=len(P0[i])
    cols=[]
    for o,(B,C) in enumerate(Y):
        L=check0[i][o].copy()
        L.update({r+n:x for r,(b,c) in enumerate(P0[i]) if (x:=(get(B,b)*get(X[o][2],c)+get(X[o][1],b)*get(C,c))%p)})
        cols.append(L)
    R,_=basis(cols,2*n)
    u=solution(R,{r:1 for r,(b,c) in enumerate(P0[i]) if (i,b,c) in T0})
    if u is None:miss.append(i)
    else:
        for j,c in u.items():A1[j][i]=c
 if miss:return len(miss),None
 # map (t,δ) to s: t=s², δ=s, and divide total by s.
 Z=[]
 for o,(B,C) in enumerate(Y):
    F0={(i,2*wa[i]-1):v for i,v in A[o].items()}
    F0.update({(i,2*wa[i]):v for i,v in A1[o].items()})
    F1={(i,2*wb[i]):v for i,v in X[o][1].items() if v}
    F1.update({(i,2*wb[i]+1):v for i,v in B.items()})
    F2={(i,2*wc[i]):v for i,v in X[o][2].items() if v}
    F2.update({(i,2*wc[i]+1):v for i,v in C.items()})
    if F0 and F1 and F2:Z.append([F0,F1,F2])
 good={(i,b,c,0):1 for i,b,c in T0}
 assert R.S.brent(Z,p)==good
 return 0,Z
def main(samples):
 rng=Random(81); marks=[o for o,t in enumerate(X) if any(get(t[0],i) for i in mid)];n=0;ok=0;best=6;bestsc=None
 for s in (1,0):
  for b in range(1<<len(marks)):
    mask={o for j,o in enumerate(marks) if b>>j&1}
    if s and mask:continue
    seed,K,keys=scen(mask,s)
    if seed is None:continue
    ok+=1
    for it in range(samples+1):
        D=seed.copy()
        if it:
            for k in K:add(D,k,rng.randrange(p))
        c,Z=fit(D,keys);n+=1
        if c<best:best=c;bestsc=(s,b,it,len(K))
        if Z:
            return dict(done=n,feasible=ok,terms=len(Z),s=s,b=b,it=it,tape=[[[i,e,v]for (i,e),v in f.items()]for t in Z for f in t])
 return dict(done=n,feasible=ok,terms=None,best=best,beststate=bestsc)
if __name__=='__main__':print(json.dumps(main(int(sys.argv[1]))),flush=True)
