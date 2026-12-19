"""Exact rational contact-targeted GL2 beam, starting from the eight 9-contact seeds."""
from collections import defaultdict, Counter
from itertools import combinations
from fractions import Fraction as Q
from pathlib import Path
import sys,argparse, json, math, random, functools
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--width',type=int,default=128)
P.add_argument('--depth',type=int,default=5);P.add_argument('--seed',type=int,default=273)
P.add_argument('--hbits',type=int,default=22)
a=P.parse_args()
rng=random.Random(a.seed)
def norm(x):
    h=next((v for v in x if v),None)
    if h is None:return
    return h,tuple(Q(v)/Q(h) for v in x)
def term(U,weight=Q(1)):
    G=[]
    for f in U:
        v=norm(f)
        if v is None:return
        h,r=v;G.append(r);weight*=h
    return tuple(G),Q(weight)
def plus(A,B,u=Q(1),v=Q(1)):return tuple(u*x+v*y for x,y in zip(A,B))
@functools.lru_cache(maxsize=400000)
def morph(B,C,H):
    # coordinates of H in the plane spanned by B,C
    p=next(i for i,v in enumerate(B) if v)
    q=next((i for i in range(len(B)) if B[p]*C[i]-C[p]*B[i]),None)
    if q is None:return
    d=B[p]*C[q]-C[p]*B[q]
    a=(H[p]*C[q]-C[p]*H[q])/d;b=(B[p]*H[q]-H[p]*B[q])/d
    if all(a*x+b*y==z for x,y,z in zip(B,C,H)):return a,b
def merge(T,U,m):
    r=[k for k in range(3) if k!=m]
    assert all(T[0][q]==U[0][q] for q in r)
    f=list(T[0]);f[m]=plus(T[0][m],U[0][m],T[1],U[1])
    return term(f)
def profile(S):
    U=[]
    for m in range(3):
        A=defaultdict(list)
        for i,z in enumerate(S):A[z[0][m]].append(i)
        U.append(A)
    pairs=[]
    for m,M in enumerate(U):
      for inds in M.values():
        for i,j in combinations(inds,2):pairs.append((i,j,m))
    D=Counter((i,j) for i,j,m in pairs)
    return U,pairs,D
def move(S,i,j,m,d,a,b,z):
    r=3-m-d
    A,wa=S[i];B,wb=S[j]
    if not wa or not wb:return
    # More than one shared leg would already allow a merge.
    p,q=A[d],B[d];c,e=A[r],B[r]
    if a:
        de=z;ga=(1-b*de/wb)*wa/a
    elif b:
        ga=z;de=wb/b
    else:return
    u0=list(A);u1=list(B)
    u0[d]=plus(p,q,a,b);u0[r]=plus(c,e,ga,de)
    u1[d]=plus(p,q,(wa/wb)*de,-ga);u1[r]=plus(c,e,b,-a*wb/wa)
    F=term(u0);G=term(u1)
    if F is None or G is None:return
    if max(hsize(F),hsize(G))>a0:return
    R=list(S);R[i]=F;R[j]=G
    return tuple(sorted(R))
@functools.lru_cache(maxsize=200000)
def hsize(T):
    p=max((v.numerator.bit_length()+v.denominator.bit_length() for r in T[0] for v in r),default=1)
    return max(p,T[1].numerator.bit_length()+T[1].denominator.bit_length())
def movers(S,A,pairs):
    zvals=(Q(0),Q(1),-Q(1),Q(1,2),-Q(1,2),Q(2),-Q(2))
    generic=[(Q(1),Q(1)),(Q(1),-Q(1)),(Q(1),Q(2)),(Q(1),Q(1,2))]
    for i,j,m in pairs:
      for d in (k for k in range(3) if k!=m):
        P,B=S[i][0][d],S[j][0][d]
        if P==B:continue
        targets={}
        for K in A[d]:
            if K in (P,B):continue
            u=morph(P,B,K)
            if u is not None:targets[u]='target'
        # Preserve original factor directions too for shears.
        targets.update({u:'base' for u in [(Q(1),Q(0)),(Q(0),Q(1))]+generic if u not in targets})
        for (u,v),flag in targets.items():
            for z in (zvals if flag=='target' else zvals[:3]):
                W=move(S,i,j,m,d,u,v,z)
                if W is not None:yield W,(i,j,m,d,str(u),str(v),str(z),flag)
def cert(S):
    X={}
    for (p,q,r),w in S:
        A=[i for i,x in enumerate(p) if x];B=[i for i,x in enumerate(q) if x];C=[i for i,x in enumerate(r) if x]
        for i in A:
          for j in B:
           for k in C:
            h=(i,j,k);v=X.get(h,Q(0))+w*p[i]*q[j]*r[k]
            if v:X[h]=v
            else:X.pop(h,None)
    M={(3*i+j,3*j+k,3*k+i):Q(1) for i in range(3) for j in range(3) for k in range(3)}
    return X==M
def output(S):
    return [dict(factors=[[str(v) for v in f] for f in x],weight=str(w)) for x,w in S]
a0=a.hbits
if __name__=='__main__':
 a0=a.hbits;F=Path(a.out);records=[];seen=set();beam=[]
 for h,R in enumerate(json.loads(Path('C-FMM-270-Ballard-mixed-noncyclic-maximal-seeds.json').read_text())):
     S=tuple(sorted(term(f) for f in R['terms']))
     if S not in seen:
         seen.add(S);beam.append((S,-1,h,[]))
     assert cert(S)
 for depth in range(a.depth):
     new=[]
     for T,last,seed,path in beam:
         A,P,DP=profile(T)
         for W,op in movers(T,A,P):
             if W in seen:continue
             seen.add(W)
             AA,PP,DD=profile(W)
             q=next((p for p,v in DD.items() if v>=2),None)
             if q:
                 i,j=q;m=next(m for m in range(3) if (i,j,m) not in PP)
                 V=merge(W[i],W[j],m)
                 S=[z for k,z in enumerate(W) if k not in (i,j)]
                 if V:S.append(V)
                 assert len(S)<=22 and cert(S)
                 O=dict(exact=True,rank=len(S),factors=output(S),seed=seed,sequence=path+[op],merge=[i,j,m])
                 F.write_text(json.dumps(O,indent=2));print('EXACT RANK',len(S),seed,path+[op],flush=True);sys.exit()
             # Reward contact-rich and light states, with deterministic diversity noise.
             score=100*len(PP)-0.07*sum(hsize(t) for t in W)+rng.random()*2
             new.append((score,W,len(PP),seed,path+[op]))
     new.sort(key=lambda x:x[0],reverse=True)
     beam=[n[1:] for n in new[:a.width]]
     r=dict(depth=depth+1,valid_neighbors=len(new),seen=len(seen),beam=len(beam),max_contacts=max([x[2] for x in new],default=0))
     records.append(r);print(r,flush=True)
     F.write_text(json.dumps(dict(records=records,exact=False,best_candidates=[
         dict(seed=s,sequence=p,contacts=h) for W,h,s,p in beam[:12]]),indent=2))
