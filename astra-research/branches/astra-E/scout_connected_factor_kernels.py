"""Find connected-support dependencies enabling rank-one tree exchanges."""
from collections import Counter,defaultdict,deque
from fractions import Fraction as F
import gzip,json,sys
from pathlib import Path
from time import perf_counter
from merge_weighted_pairs_exact import load,read,norm
from rankone_slice_locus_packets import kernel
from scout_collision_packets import rank
HERE=Path(__file__).resolve().parent


def components(A,S):
    out=[];Q=set(S)
    while Q:
        m=min(Q);Q.remove(m);H=[m];U=deque([m])
        while U:
            i=U.popleft()
            for k in sorted(A.get(i,())&Q):Q.remove(k);H.append(k);U.append(k)
        out.append(sorted(H))
    return out


def lex_kernel(ids,V):
    U=[dict(V[i]) for i in ids];J=sorted({k for a in U for k in a});A=[[a.get(k,0) for a in U] for k in J];return kernel(A,len(ids))


def connected(R,A,V):
    if len(R)<3 or rank([V[i] for i in R])==len(R):return []
    Q=lex_kernel(R,V)
    if not Q:return []
    live={i for i in range(len(R)) if any(q[i] for q in Q)};U={R[i] for i in live};C=components(A,U)
    if len(C)>1 or len(U)<len(R):
        out=[]
        for g in C:out+=connected(g,A,V)
        return out
    # Generic linear combination with all support coordinates nonzero.
    for t in range(1,len(R)*len(Q)+3):
        W=[sum(q[i]*t**j for j,q in enumerate(Q)) for i in range(len(R))]
        if all(W):return [(R,W)]
    raise ArithmeticError('not enough coefficient samples')


def scout(p):
    start=perf_counter();M=[{} for _ in range(3)];F0=[[] for _ in range(3)];G=[defaultdict(list) for _ in range(3)];T=[]
    with gzip.open(p,'rt') as s:
        shape,n=load(s)
        for i,L in enumerate(s):
            _,Q=read(L);V=[]
            for j,f in enumerate(Q):
                x,_=norm(f);k=M[j].get(x)
                if k is None:k=len(F0[j]);M[j][x]=k;F0[j].append(x)
                G[j][k].append(i);V.append(k)
            T.append(tuple(V))
    assert len(T)==n
    for m in M:m.clear()
    all=[];out={}
    for j in range(3):
        A=defaultdict(set)
        for p0 in ((j+1)%3,(j+2)%3):
            for q in G[p0].values():
                if len(q)<2:continue
                for i in q:A[i].update(k for k in q if i!=k)
        C=components(A,A);stats=Counter(map(len,C));V=[F0[j][t[j]] for t in T];ret=[]
        for U in C:
            for R,W in connected(U,A,V):
                # Build a rooted spanning tree whose edges are rank-one-pair
                # combinations thanks to a shared factor.
                Fedge=[];k=R[0];B={k};Q=deque([k]);Y=set(R)
                while Q:
                    x=Q.popleft()
                    for u in sorted(A[x]&(Y-B)):
                        B.add(u);Q.append(u);Fedge.append((u,x))
                assert len(B)==len(R)
                a=dict(factor=j,indices=R,coeff=[str(v) for v in W],tree=Fedge);ret.append(a);all.append(a)
        print(j,'non-singleton components',len(C),'max',max(stats,default=0),'connected kernels',len(ret),'secs',round(perf_counter()-start,2),flush=True)
        out[j]=dict(histogram=dict(sorted(stats.items())),found=ret)
    E=[];W=set()
    for q in sorted(all,key=lambda x:len(x['indices'])):
        if not W.intersection(q['indices']):E.append(q);W.update(q['indices'])
    result=dict(source=p,rank=n,shape=shape,disjoint=len(E),chosen=E,all=out)
    (HERE/(Path(p).name.removesuffix('.txt.gz')+'-connected-factor-kernels.json')).write_text(json.dumps(result,indent=2));print('disjoint',len(E),flush=True)

if __name__=='__main__':scout(sys.argv[1])
