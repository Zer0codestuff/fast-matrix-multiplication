"""Two independent cones through one crossing term followed by a rank-one conic move."""
from fractions import Fraction as Q
from itertools import combinations
from collections import defaultdict, Counter
from pathlib import Path
import math,json,sys
import numpy as np
from packet_313_prepared_conic import X, span_t, prep, fields, count_dict

def pencil_pairs(M,g,h):
    u,v=M[g],M[h]
    a=int(np.flatnonzero(u)[0])
    q=np.flatnonzero((u[a]*v-v[a]*u)%X.mod)
    if not len(q):return set()
    b=int(q[0]);d=int(u[a]*v[b]-u[b]*v[a])%X.mod
    R=(M*d-(M[:,a]*v[b]-M[:,b]*v[a])[:,None]*u-(u[a]*M[:,b]-u[b]*M[:,a])[:,None]*v)%X.mod
    H=defaultdict(list);zero=[]
    for i,w in enumerate(R):
        if i in (g,h):continue
        z=np.flatnonzero(w)
        if not len(z):zero.append(i);continue
        k=int(z[0]);H[(w*pow(int(w[k]),-1,X.mod)%X.mod).astype(np.int32).tobytes()].append(i)
    pairs={tuple(sorted((i,j))) for J in H.values() for i,j in combinations(J,2)}
    pairs.update(tuple(sorted((i,j))) for i in zero for j in range(len(X.T)) if j not in (g,h,i))
    return pairs

def modify(i,Z):
    X.T[i]=(Z[0],fields(Z[1:]))
    for M,j in zip(X.A,Z[1:]):M[i]=j

def main(kind=1):
    dirty=set(X.dirty)
    Al=[G%X.mod for G in X.A]
    go=defaultdict(list)
    for k in range(3):
        groups=defaultdict(list)
        for i,v in enumerate(X.A[k]):groups[tuple(int(x) for x in v)].append(i)
        for G in groups.values():
            if len(G)<2:continue
            for i,j in combinations(G,2):go[i].append((k,j));go[j].append((k,i))
    S=set();P={}
    for g,L in go.items():
        for k,h in L:
            for a,l in L:
                if a==k or h==l:continue
                b=3-a-k
                key=(b,g,h);q=(k,g,l)
                if key not in P:P[key]=pencil_pairs(Al[b],g,h)
                if q not in P:P[q]=pencil_pairs(Al[k],g,l)
                for i,j in P[key]&P[q]:
                    if h in (i,j) or l in (i,j):continue
                    if sum(t in dirty for t in (g,h,l,i,j))<kind:continue
                    t0=span_t(X.A[b],g,h,i,j);t1=span_t(X.A[k],g,l,i,j)
                    if t0 is None or t1 is None:continue
                    if max(abs(x.numerator)+x.denominator for x in (t0,t1))>2000:continue
                    S.add((g,h,l,k,a,i,j,t0,t1))
    print('preparable double conics',len(S),flush=True)
    stats=Counter();out=[]
    for g,h,l,k,a,i,j,t0,t1 in sorted(S):
        ids=tuple(sorted((g,h,l,i,j)))
        old=X.cost([X.T[t] for t in ids])
        cached={u:(X.T[u],[M[u].copy() for M in X.A]) for u in (g,h,l)}
        try:
            G,H=prep(k,g,h,3-k-a,t0)
            if not G[0] or not H[0] or not X.inside(H[0].denominator):continue
            modify(g,G)
            J,L=prep(a,g,l,k,t1)
            if not J[0] or not L[0] or not X.inside(L[0].denominator):continue
            modify(g,J)
            for x,U in X.tri(a,tuple(sorted((g,i,j)))):
                Z=[*U,H,L];v=X.cost(Z)
                stats[len(Z),v[0]-old[0],v[1]-old[1],v[2]]+=1
                if len(Z)<5 or (v[:2]<old[:2] and v[2]):
                    w=dict(sha=X.sha,ids=ids,old=old,new=v,prep=[[k,g,h,3-k-a,str(t0)],[a,g,l,k,str(t1)]],
                           conic_axis=a,replacement=X.encode(Z))
                    out.append(w)
                    Path('packet_313_double_prepared_conic_witnesses.json').write_text(json.dumps(out,indent=2)+'\n')
                    print('WIN',w,flush=True)
                    if len(Z)<5 or v[0]<old[0]:return
        finally:
            for u,(w,J) in cached.items():
                X.T[u]=w
                for M,r in zip(X.A,J):M[u]=r
    Q=dict(sha=X.sha,total_candidates=len(S),counts=count_dict(stats),findings=[{k:v for k,v in w.items() if k!='replacement'} for w in out])
    Path('packet_313_double_prepared_conic_result.json').write_text(json.dumps(Q,indent=2)+'\n');print(Q,flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
