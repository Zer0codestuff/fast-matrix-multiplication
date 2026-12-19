"""Exact signed arithmetic costs for all ordered pure A/B pivots in E38/E41."""
from collections import Counter
from functools import cache
from math import inf
from pathlib import Path
import json
from scout_E37_pair_patch_arc_gauge import arcs
from E41_two_leg_arithmetic import arcs_B
from compact_cubic_A_palette import orient,forest,support
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'

def target_set(U,mode,p,q=None,mask=0):
    W=tuple(U['orientation']);E=tuple(zip(W,W[1:]+W[:1]))
    P=[((k,tuple(V),b),v)for (k,V,b),v in U['terms'] if k!='edge']
    piv,sg=P[p];X={}
    for i,(tag,u) in enumerate(P):
        if i in (p,q):continue
        R=Counter()
        for t,s in ((tag,1),(piv,-u*sg)):
            for k,x,y,j in (arcs(t) if mode==0 else arcs_B(t)):R[x,y,k]+=j*s
        S=[]
        for j,(x,y) in enumerate(E):
            v=[R[x,y,k] for k in range(4)]
            if mode==0:
                v[2]-=v[3];v[3]=0
                if mask&(1<<j):v[0]-=v[1];v[1]=0
            S.append(tuple(v))
        X[i]=orient(tuple(S))[0]
    return tuple(sorted(set(X.values())))

@cache
def cost(Z,search=True):
    H,q=forest(Z)
    if not search:return q
    D=[inf]*(1<<len(Z));D[0]=0;W=len(D)-1
    plus={}
    nodes={x:i for i,x in enumerate(Z)}
    for i,x in enumerate(Z):
        for j,y in enumerate(Z[:i]):
            for s in (-1,1):
                W0=tuple(tuple(a+s*b for a,b in zip(u,v)) for u,v in zip(x,y))
                if any(any(J) for J in W0):
                    h=nodes.get(orient(W0)[0]);
                    if h is not None:plus.setdefault(h,[]).append((1<<i)|(1<<j))
    nbr=[]
    for i,x in enumerate(Z):
        nbr.append(sum(1<<j for j,y in enumerate(Z) if i!=j and any(sum(any(a!=s*b for a,b in zip(u,v)) for u,v in zip(x,y))==1 for s in (-1,1))))
    for s in range(W):
        for j,T in enumerate(Z):
            if s&(1<<j):continue
            v=s|(1<<j);k=max(0,support(T)-1)
            if nbr[j]&s or any((x&s)==x for x in plus.get(j,())):k=min(k,1)
            D[v]=min(D[v],D[s]+k)
    assert D[W]<=q;return D[W]

def run():
    A=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text());full=[]
    for U in A:
        Z=[]
        for p in range(8):
            for q in range(8):
                if p==q:continue
                X=target_set(U,0,p,q,7);Y=target_set(U,1,q,p)
                Z.append(dict(Apivot=p,Bpivot=q,A=cost(X),B=cost(Y),forest=[cost(X,False),cost(Y,False)],sum=cost(X)+cost(Y),A_masks=[cost(target_set(U,0,p,None,m)) for m in range(8)]))
        Z.sort(key=lambda t:(t['sum'],t['A'],t['B'],t['Apivot'],t['Bpivot']));full.append(dict(orientation=U['orientation'],top=Z[:16],all=Z));print('orientation',U['orientation'],'best',Z[:8],flush=True)
    (HERE/'B-CUBIC-PIVOT-PORTFOLIO.json').write_text(json.dumps(full,indent=2)+'\n')
if __name__=='__main__':run()
