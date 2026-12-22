#!/usr/bin/env python3
"""Sample the exact outside A solutions first, then solve orthogonality for row3 tangents."""
import F778_P5_TANGENT_CLUSTER_GRADED_REPAIR as C
from F779_P5_GRADED_TANGENT_RANDOM_BASE import randcomb
from random import Random
import sys,json

def null(M,w=11):
 cols=[{i:v[j] for i,v in enumerate(M) if v[j]} for j in range(w)]
 return C.basis(cols,len(M))[1]
def vec(D):return [D.get(i,0) for i in range(11)]
def pick(K,r,iter):
 yield {}
 for a in K:yield a
 for j in range(iter):yield randcomb(K,r)
r=Random(87);p=C.p
pre=[];T0=C.T0
for i in C.outside:
 B,K=C.basis(C.check0[i],len(C.P0[i]))
 z=C.solution(B,{j:1 for j,(b,c) in enumerate(C.P0[i]) if (i,b,c) in C.T0})
 assert z;pre.append((i,z,K))
print('outside',[(i,len(k))for i,z,k in pre],flush=True)

# The central A^0 columns must be in the kernel of all low prefix constraints of the old pair menu.
i=C.mid[0];rr=C.P0[i];cols=[{j:z for j,(b,c) in enumerate(rr) if (z:=C.get(B,b)*C.get(D,c)%p)} for A,B,D in C.X]
_,K=C.basis(cols,len(rr)); K=[vec(z) for z in K]
CC={j:[C.get(D,j) for A,B,D in C.X]for j in C.ck}
def main(trials):
 tot=0;good=0;bmax=[0,0]
 for it in range(trials):
    A1={};Q={31:[],32:[]}
    for i,base,ker in pre:
        v=base.copy()
        if it:C.add(v,randcomb(ker,r),1)
        v=vec(v);A1[i]=v
        for b,c in C.P0[i]:
            if b in Q:Q[b].append([a*w%p for a,w in zip(v,CC[c])])
    R1,R2=[null(Q[i])for i in (31,32)]
    bmax=max(bmax,[len(R1),len(R2)])
    if not R1 or not R2:continue
    for D1 in pick(R1,r,10):
        if not D1:continue
        f=vec(D1)
        def pr(a,cc):return sum(u*v*w for u,v,w in zip(a,f,CC[cc]))%p
        K1=null([[pr(a,c) for a in K] for c in (12,22)],len(K))
        KK=[[sum(w.get(j,0)*K[j][i] for j in range(len(K)))%p for i in range(11)] for w in K1]
        if len(KK)<2:continue
        for D2 in pick(R2,r,12):
            if not D2:continue
            d=vec(D2)
            def value(a):
                q=[pr(a,c) for c in (11,21)]+[sum(u*v*w for u,v,w in zip(a,d,CC[c]))%p for c in (12,22)]
                return {i:x for i,x in enumerate(q) if x}
            vals=[value(a) for a in KK];DB,sk=C.basis(vals,4)
            x=C.solution(DB,{0:1,2:1});y=C.solution(DB,{1:1,3:1});tot+=1
            if x is None or y is None:continue
            A0={i:[sum(c*KK[j][k]for j,c in z.items())%p for k in range(11)]for i,z in zip(C.mid,(x,y))}
            Z=[]
            for j in range(11):
                u={(i,2*C.wa[i]-1):a[j] for i,a in A0.items() if a[j]}
                u.update({(i,2*C.wa[i]):a[j]for i,a in A1.items() if a[j]})
                b={(i,2*C.wb[i]):c for i,c in C.X[j][1].items() if c}
                if f[j]:b[31,2*C.wb[31]+1]=f[j]
                if d[j]:b[32,2*C.wb[32]+1]=d[j]
                c={(i,2*C.wc[i]):v for i,v in C.X[j][2].items() if v}
                if u and b and c:Z.append([u,b,c])
            assert C.R.S.brent(Z,p)=={(i,b,c,0):1 for i,b,c in C.T0}
            return dict(it=it,checked=tot,terms=len(Z),tape=[[[i,e,v]for (i,e),v in f.items()]for t in Z for f in t])
 return dict(trials=trials,checked=tot,terms=None,maxnull=bmax)
if __name__=='__main__':print(json.dumps(main(int(sys.argv[1]))),flush=True)
