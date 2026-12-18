"""Numerical-size exact exploratory hidden curves on ordinary/fixed edge packets."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product,combinations,permutations
from math import isqrt
from random import Random
from time import perf_counter
from pathlib import Path
import json
from edge_pair_abstract import abstract
from rankone_slice_locus_packets import kernel
from instantiate_symbolic_sparse import setup,coordinates,form,native
from merge_weighted_pairs_exact import normalize,norm
HERE=Path(__file__).resolve().parent

def run(d):
    t0=perf_counter();f,dead,delta,new=setup(d,'a2-final2');R=coordinates(d,delta);ri=[{v:i for i,v in enumerate(r)} for r in R];out=[];rng=Random(62593)
    def pair(src,a,b,j):
        T=('edge',(a,b),src);w,g=form(f,T,j,R,delta);X=native(ri,{k:k for k in range(6,d)},j,g)[1:];return {i:w*q for i,q in zip(X[::2],X[1::2])}
    def virt(A,x):
        j,D=A[1];r=[v.copy() for v in A[0]]
        for k,b in D.items():r[j][k]=r[j].get(k,0)+x*b
        return [{k:y for k,y in z.items() if y} for z in r]
    def evaluation(F,x):
        return sum(x.get(k,0)*v for k,v in F.items())
    B=abstract()
    for a in range(6):
        E=[[pair(i%12,*(q if i<12 else tuple(reversed(q))),j) for j in range(3)] for i in range(24) for q in [(a,6)]]
        H={i for i in range(24) if ('edge',((a,6) if i<12 else (6,a)),i%12) in dead}
        active={i for i in range(24) if i not in H and all(E[i])};unexplained=[i for i in H if all(E[i])]
        candidates={}
        for i in range(24):
            rr,kk=divmod(i%12,3)
            if rr not in (1,3):continue
            j=(-kk)%3;s0=(12 if i<12 else 0)+3+(1-j)%3
            W={k:v*(1 if rr==1 else -1) for k,v in E[s0][j].items()}
            candidates[i]=(j,W)
        coeff=[0,0,0]
        for j in range(3):
            U=kernel([[v[j][q] for w,v in B] for q in range(13)],24);D=set().union(*(E[i][j].keys() for i in range(24)))
            coeff[j]=sum(any(sum(u*E[i][j].get(k,0) for i,u in enumerate(q) if u) for k in D) for q in U)
        deriv=None
        if not any(coeff) and not unexplained:deriv='exact by abstract map'
        else:
            ss=[]
            for _ in range(8):
                V=[{u:rng.randrange(-3,4) for u in range(len(R[j])*len(R[(j+1)%3]))} for j in range(3)];ar=0
                for i,(j,W) in candidates.items():
                    if i in unexplained:continue
                    p=evaluation(W,V[j]);a0,b0=(j+1)%3,(j+2)%3
                    ar+=p*evaluation(E[i][a0],V[a0])*evaluation(E[i][b0],V[b0])
                ss.append(ar)
            deriv='sample zero only' if not any(ss) else 'not an identity'
        drops=[];special0=[]
        def roots(x):
            a,b,c=x
            if c==0:return [-a/b] if b else []
            d=b*b-4*a*c
            if d<0:return []
            x,y=isqrt(d.numerator),isqrt(d.denominator)
            if x*x!=d.numerator or y*y!=d.denominator:return []
            t=F(x,y);return [(-b+t)/(2*c),(-b-t)/(2*c)]
        def collision(i,h,j):
            A,C=E[i][j],E[h][j];B=candidates.get(i,(-1,{}));D=candidates.get(h,(-1,{}))
            B=B[1] if B[0]==j else {};D=D[1] if D[0]==j else {}
            if not (B or D):return []
            q=[]
            for x,y in combinations(A.keys()|B.keys()|C.keys()|D.keys(),2):
                a,b,c,d=A.get(x,0),B.get(x,0),C.get(x,0),D.get(x,0)
                e,f,g,h=A.get(y,0),B.get(y,0),C.get(y,0),D.get(y,0)
                q0=(a*g-c*e,a*h+b*g-c*f-d*e,b*h-d*f)
                if q0!=(0,0,0):
                    q.append(tuple(F(t) for t in q0))
                    if len(q)==1 and not roots(q0 if isinstance(q0[0],F) else tuple(F(t) for t in q0)):return []
            if not q:return []
            return [x for x in roots(q[0]) if all(a+b*x+c*x*x==0 for a,b,c in q)]
        def line(A,B,C):
            A,B,C=map(dict,(A,B,C));J=A.keys()|B.keys()
            if not C.keys()<=J:return
            x=next(iter(C));q=C[x];a,b=A.get(x,0),B.get(x,0);r=None
            for y in J:
                x0=A.get(y,0)*q-C.get(y,0)*a;x1=B.get(y,0)*q-C.get(y,0)*b
                if x1:
                    if r is None:r=F(-x0,x1)
                    elif x0+x1*r:return
                elif x0:return
            return r if r else None
        def flip(T):
            for i,h,k in permutations(T,3):
                for s,t,r in permutations(range(3)):
                    if T[i][s]==T[h][s] and T[i][r]==T[k][r] and T[i][t]!=T[k][t]:
                        z=line(T[i][t],T[h][t],T[k][t])
                        if z:return dict(i=i,h=h,k=k,modes=(s,t,r),parameter=str(z))
        if deriv!='not an identity':
            P0={F(x) for x in range(-4,5) if x}
            for i,(j,W) in candidates.items():
                F0=E[i][j]
                if W:
                    q=next(iter(W));h=-F0.get(q,0)/W[q]
                    if h:P0.add(h)
            for i,h in combinations(range(24),2):
                for j in range(3):
                    R0=collision(i,h,j)
                    if R0:special0.append((i,h,j,list(map(str,R0))));P0.update(R0)
            for x in sorted(P0):
                G=[];merged=Counter();N0={}
                for i in range(24):
                    if i in unexplained:continue
                    V=virt((E[i],candidates.get(i,(0,{}))),x)
                    if not all(V):continue
                    G.append(i);V=[normalize(t)[1] for t in V]
                    V=[norm(t)[0] for t in V];N0[i]=V
                    for j in range(3):merged[j,V[(j+1)%3],V[(j+2)%3]]+=1
                n=len(G);best=n-max((sum(v-1 for k,v in merged.items() if k[0]==j) for j in range(3)),default=0)
                extra=flip(N0) if x else None
                if best<len(active) or extra:drops.append(dict(parameter=str(x),survive=n,after_merge=best,net=len(active)-best,post_deformation_flip=extra))
        row=dict(anchor=a,base_active=len(active),omitted_not_zero=unexplained,failed_factor_relations=coeff,derivative=deriv,positive_proposals=drops,nonpermanent_collision_roots=special0);out.append(row)
        print(row,'seconds',round(perf_counter()-t0,1),flush=True)
        (HERE/f'd{d}-hidden-anchored-edge-collision-scout.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
