"""Find crossed 4→3 shears with different altered factor axes."""
from array import array
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import permutations,combinations
from pathlib import Path
from time import perf_counter
import gzip,json,sys
from merge_weighted_pairs_exact import load,read,norm
HERE=Path(__file__).resolve().parent


def run(p):
    start=perf_counter();M=[{} for _ in range(3)];U=[[] for _ in range(3)];G=[defaultdict(list) for _ in range(3)];L=[]
    with gzip.open(p,'rt') as s:
        shape,n=load(s)
        for k,r in enumerate(s):
            _,V=read(r);I=[]
            for f,m in enumerate(V):
                v,_=norm(m);i=M[f].get(v)
                if i is None:i=len(U[f]);M[f][v]=i;U[f].append(v)
                I.append(i);G[f][i].append(k)
            L.append(tuple(I))
    assert len(L)==n
    for a in M:a.clear()
    O=[defaultdict(lambda:array('I')) for i in range(3)]
    for f,V in enumerate(U):
        for k,x in enumerate(V):
            for i,_ in x:O[f][i].append(k)
    print('loaded',shape,n,'individual factors',[len(u) for u in U],'seconds',round(perf_counter()-start,2),flush=True)
    @memo(36000)
    def data(f,i):return dict(U[f][i])
    @memo(30000)
    def pencil(f,j,k):
        X,Y=data(f,j),data(f,k);I=X.keys()|Y.keys();R=sorted(I,key=lambda q:len(O[f][q]));q=R[0];u,v=X.get(q,0),Y.get(q,0)
        for r in R[1:]:
            x,y=X.get(r,0),Y.get(r,0);d=u*y-v*x
            if d:break
        else:return ()
        # Every nonzero vector in this pencil has either a q or an r entry.
        C=set(O[f][q]);C.update(O[f][r]);C.discard(j);C.discard(k);Q=[]
        for h in C:
            Z=data(f,h)
            if not Z.keys()<=I:continue
            A,B=Z.get(q,0),Z.get(r,0);e,c=y*A-v*B,u*B-x*A
            if not(e and c):continue
            if all(e*X.get(i,0)+c*Y.get(i,0)==d*Z.get(i,0) for i in I):Q.append((h,F(e,d),F(c,d)))
        return Q
    offers=[]
    for a,s,r in permutations(range(3)):
        k=0
        for B in G[s].values():
            if len(B)<2:continue
            for i,j in combinations(B,2):
                f,g=L[i][a],L[j][a];flip=f>g
                for z,x,y in pencil(a,min(f,g),max(f,g)):
                    if flip:x,y=y,x
                    offers.append((i,j,a,s,z,x,y));offers.append((j,i,a,s,z,y,x));k+=2
        print('offers',a,s,k,'seconds',round(perf_counter()-start,2),flush=True)
    J=defaultdict(list)
    for h in offers:
        i,j,a,s,t,x,y=h
        for o in range(3):
            if a!=o:J[a,o,t,L[i][o]].append(h)
    F0=[];done=set()
    for (a,o,x,y),B in J.items():
        C=J.get((o,a,y,x),())
        for h in B:
            for p0 in C:
                if len({h[0],h[1],p0[0],p0[1]})<4:continue
                V=tuple(sorted((h,p0)))
                if V in done:continue
                done.add(V);F0.append(V)
    W=Counter(a[i] for q in F0 for a in q for i in (0,1));sel=[];used=set()
    for q in sorted(F0,key=lambda a:sum(W[v[i]] for v in a for i in (0,1))):
        P={v[i] for v in q for i in (0,1)}
        if not P&used:sel.append(q);used.update(P)
    print('offers',len(offers),'hits',len(F0),'disjoint',len(sel),'seconds',round(perf_counter()-start,2),flush=True)
    def pack(v):
        i,j,a,s,t,x,y=v;return dict(i=i,j=j,altered=a,shared=s,target=t,lam=str(x),mu=str(y))
    obj=dict(source=str(p),rank=n,shape=shape,offers=len(offers),hits=len(F0),disjoint=len(sel),chosen=[list(map(pack,x)) for x in sel],candidates=[list(map(pack,x)) for x in F0])
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-crossed-double-shear-scout.json')).write_text(json.dumps(obj,indent=2))

if __name__=='__main__':run(sys.argv[1])
