"""One exact preparatory flip followed by a newly exposed mixed triple conic."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict, Counter
from pathlib import Path
import math,json,sys
import numpy as np
import packet_313_cross_conics as X

def keygroups(M,t):
    g=M[t];j=int(np.flatnonzero(g)[0]);q=(M-M[:,j,None]*g[None,:]*pow(int(g[j]),-1,X.mod))%X.mod
    H=defaultdict(list);zero=[]
    for i,w in enumerate(q):
        if i==t:continue
        z=np.flatnonzero(w)
        if not len(z):zero.append(i);continue
        k=int(z[0]);H[(w*pow(int(w[k]),-1,X.mod)%X.mod).astype(np.int32).tobytes()].append(i)
    return H,zero

def span_t(M,g,h,i,j):
    u,v=M[i],M[j]
    L=X.pp(u,v)
    if L is None:return None
    a,b=L
    u=list(map(int,u));v=list(map(int,v))
    def quotient(M0):
        w=list(map(int,M0));d=u[a]*v[b]-u[b]*v[a]
        p,q=w[a]*v[b]-w[b]*v[a],u[a]*w[b]-u[b]*w[a]
        return [r*d-p*s-q*t for r,s,t in zip(w,u,v)]
    a0=quotient(M[g]);b0=quotient(M[h])
    if not any(a0):return None # conic already there
    k=next((k for k,y in enumerate(b0) if y),None)
    if k is None:return None
    t=Q(-a0[k],b0[k])
    if t and all(x+t*y==0 for x,y in zip(a0,b0)):return t

def fields(U):
    z=[]
    for F in U:z.append([(i,int(a)) for i,a in enumerate(F) if a])
    return z

def prep(k,g,h,a,s):
    j=3-k-a
    U=[X.A[p][g].tolist() for p in range(3)]
    V=[X.A[p][h].tolist() for p in range(3)]
    wg=X.T[g][0];wh=X.T[h][0]
    ag,Ug=X.norm_any(Q(int(x))+s*int(y) for x,y in zip(U[a],V[a]))
    ah,Vh=X.norm_any(Q(int(x))-s*(wg/wh)*int(y) for x,y in zip(V[j],U[j]))
    U[a]=Ug;V[j]=Vh
    return (wg*ag,*U),(wh*ah,*V)

def main(max_candidates=10000,kind=1):
    Di=set(X.dirty)
    Al=[G%X.mod for G in X.A]
    go=[]
    for k in range(3):
        groups=defaultdict(list)
        for i,v in enumerate(X.A[k]):groups[tuple(int(x) for x in v)].append(i)
        for G in groups.values():
            if len(G)<2:continue
            for i,j in combinations(G,2):go.extend([(k,i,j),(k,j,i)])
    K={}
    for k,g,h in go:
      for a in range(3):
        if a==k:continue
        for c in range(3):
         if a==c:continue
         m=3-a-c
         H,P=keygroups(Al[c],g)
         pairs={tuple(sorted((i,j))) for J in H.values() for i,j in combinations(J,2)}
         pairs.update(tuple(sorted((i,j))) for i in P for j in range(len(X.T)) if j not in (g,h,i))
         for i,j in pairs:
            if h in (i,j):continue
            old_dirty=sum(v in Di for v in (g,h,i,j))
            if old_dirty<kind:continue
            t=span_t(X.A[a],g,h,i,j)
            if t is None or t.denominator>2000 or abs(t.numerator)>2000:continue
            K[k,g,h,a,m,i,j]=t
    print('preparable conics',len(K),flush=True)
    if len(K)>max_candidates:
        print('subset cap',max_candidates,flush=True)
    counts=Counter();wins=[]
    for n,((k,g,h,a,m,i,j),s) in enumerate(sorted(K.items())[:max_candidates]):
        ids=tuple(sorted((g,i,j)))
        old=X.cost([X.T[t] for t in (g,h,i,j)])
        L,R=prep(k,g,h,a,s)
        if not L[0] or not R[0] or not X.inside(R[0].denominator):continue
        cached=[G[g].copy() for G in X.A];o=X.T[g]
        X.T[g]=(L[0],fields(L[1:]))
        for F,u in zip(X.A,L[1:]):F[g]=u
        try:
            for z,U in X.tri(m,ids):
                Z=[*U,R]
                v=X.cost(Z)
                counts[(len(Z),v[0]-old[0],v[1]-old[1],v[2])]+=1
                if len(Z)<4 or (v[:2]<old[:2] and v[2]):
                    w=dict(sha=X.sha,ids=sorted((g,h,i,j)),prep=[k,g,h,a,str(s)],conic_axis=m,
                           old=old,new=v,replacement=X.encode(Z))
                    wins.append(w)
                    Path('packet_313_prepared_conic_witnesses.json').write_text(json.dumps(wins,indent=2)+'\n')
                    print('WIN',w,flush=True)
                    if len(Z)<4 or v[0]<old[0]:return
        finally:
            X.T[g]=o
            for M,u in zip(X.A,cached):M[g]=u
    out=dict(sha=X.sha,all_candidates=len(K),evaluations=count_dict(counts),wins=[{k:v for k,v in x.items() if k!='replacement'} for x in wins])
    Path('packet_313_prepared_conic_result.json').write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)

def count_dict(C):return {str(k):v for k,v in C.items()}
if __name__=='__main__':main(*map(int,sys.argv[1:]))
