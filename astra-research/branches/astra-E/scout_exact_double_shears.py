"""Find a 4→3 via intersecting two distinct shared-factor pencil spans."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache as memo
from itertools import permutations,combinations
from pathlib import Path
from time import perf_counter
import gzip,json,sys
from merge_weighted_pairs_exact import load,read,norm
HERE=Path(__file__).resolve().parent


def null_basis(A):
    B={}
    for r in A:
        v=list(map(F,r))
        for k,r in sorted(B.items()):
            c=v[k]
            if c:v=[x-c*y for x,y in zip(v,r)]
        h=next((k for k,x in enumerate(v) if x),None)
        if h is None:continue
        c=v[h];B[h]=[x/c for x in v]
        if len(B)==4:return []
    R=[]
    for i in sorted(set(range(4))-set(B)):
        v=[F(0)]*4;v[i]=F(1)
        for j,r in sorted(B.items(),reverse=True):v[j]=-sum(r[k]*v[k] for k in range(j+1,4))
        R.append(v)
    return R


def run(p):
    t0=perf_counter();M=[{} for _ in range(3)];U=[[] for _ in range(3)];G=[defaultdict(list) for _ in range(3)];L=[]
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
    for c in M:c.clear()
    print('loaded',shape,n,'individual factors',[len(u) for u in U],'seconds',round(perf_counter()-t0,2),flush=True)
    @memo(36000)
    def data(f,i):return dict(U[f][i])
    @memo(60000)
    def intersect(t,a,b,c,d):
        X,Y,Z,W=(data(t,i) for i in (a,b,c,d))
        l=X.keys()|Y.keys();r=Z.keys()|W.keys()
        if not (l&r):return
        order=sorted(l|r,key=lambda i:(i in l and i in r,i))
        N=null_basis((X.get(i,0),Y.get(i,0),-Z.get(i,0),-W.get(i,0)) for i in order)
        if not N:return
        if len(N)>2:raise ArithmeticError('degenerate pencils in verified candidate list')
        for v in N:
            if v[0] and v[2]:return v
        if len(N)>1:
            v=[a+b for a,b in zip(*N)]
            if v[0] and v[2]:return v
    cand=[]
    for s,t,r in permutations(range(3)):
        q=g=0
        for B in G[r].values():
            if len(B)<2:continue
            for i,k in combinations(B,2):
                if L[i][s]==L[k][s]:continue
                A,C=G[s][L[i][s]],G[s][L[k][s]]
                if len(A)<2 or len(C)<2:continue
                for j in A:
                    if j==i:continue
                    for l in C:
                        if l==k:continue
                        assert len({i,j,k,l})==4
                        q+=1;V=intersect(t,L[i][t],L[j][t],L[k][t],L[l][t]);
                        if V:
                            g+=1;h=dict(shared=s,changed=t,keep=r,i=i,j=j,k=k,l=l,relation=list(map(str,V)));cand.append(h)
        print(s,t,r,'four packets',q,'hits',g,'secs',round(perf_counter()-t0,2),flush=True)
    K=Counter(h[v] for h in cand for v in ('i','j','k','l'));used=set();sel=[]
    for h in sorted(cand,key=lambda t:(sum(K[t[k]] for k in ('i','j','k','l')),t['i'],t['k'])):
        V={h[k] for k in ('i','j','k','l')}
        if not used.intersection(V):sel.append(h);used.update(V)
    obj=dict(source=str(p),shape=shape,rank=n,all_hits=len(cand),disjoint_greedy=len(sel),chosen=sel,hits=cand)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-double-shear-scout.json')).write_text(json.dumps(obj,indent=2));print('disjoint greedy',len(sel),flush=True)

if __name__=='__main__':run(sys.argv[1])
