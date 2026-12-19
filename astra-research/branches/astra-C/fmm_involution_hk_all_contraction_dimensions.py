"""Use the span of every output row/column of a contraction subspace, not a single covector."""
import argparse,glob,json
from itertools import product,combinations,permutations
from pathlib import Path
import numpy as np
from sympy import sympify
from fmm_involution_hk_support import get_space,exact_side
from fmm_involution_hk_parametric import common_factors,trim,dot,nz

def prem(s):
    return sum(s[i]>s[j] for i,j in combinations(range(len(s)),2))%2

def add(A,B):
    key=max(len(A),len(B))
    return trim(tuple((A[i] if i<len(A) else 0)+(B[i] if i<len(B) else 0) for i in range(key)))
def mul(A,B):
    c=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        for j,b in enumerate(B):c[i+j]+=a*b
    return trim(c)

def determinants(M,n):
    if n==1:return tuple(sorted(set(x for row in M for x in row if nz(x))))
    ans=set()
    for I,J in product(combinations(range(len(M)),n),combinations(range(len(M[0])),n)):
        S=(0,)
        for p in permutations(range(n)):
            x=((-1)**prem(p),)
            for i,j in enumerate(p):x=mul(x,M[I[i]][J[j]])
            S=add(S,x)
        if nz(S):ans.add(S)
    return tuple(sorted(ans))

def threshold(M):
    out=[]
    for n in range(1,min(len(M),len(M[0]))+1):
        H=determinants(M,n)
        if not H:break
        out.append(common_factors(H))
    return out

def contraction(R,S,new,slopes=False):
    V=tuple(R[i] for i in range(len(R)) if i not in S)
    N=get_space(V)[1];U=[]
    if not new or 9 in S:U=[(v,(0,)*6) for v in N]
    else:
        new0,new1=new
        ds=[(dot(v,new0),dot(v,new1)) for v in N]
        pp=next((i for i,a in enumerate(ds) if nz(a)),None)
        if pp is None:U=[(v,(0,)*6) for v in N]
        else:
            a,b=ds[pp];w=N[pp]
            for i,((c,d),v) in enumerate(zip(ds,N)):
                if i!=pp:U.append((tuple(a*x-c*y for x,y in zip(v,w)),tuple(b*x-d*y for x,y in zip(v,w))))
    if not U:return None
    exc=set();exact=True
    for i in S:
        if new and i==9:
            ps=[trim((dot(a,new[0]),dot(a,new[1])+dot(b,new[0]),dot(b,new[1]))) for a,b in U]
        else:ps=[trim((dot(a,R[i]),dot(b,R[i]))) for a,b in U]
        T=tuple(sorted(set(P for P in ps if nz(P))))
        if not T:exact=False;break
        exc.update(common_factors(T))
    L1=[];L2=[]
    for a,b in U:
        q=[trim((x,y)) for x,y in zip(a,b)]
        L1.extend([q[0::2],q[1::2]]) # two columns in K^3
        L2.extend([q[0:2],q[2:4],q[4:6]]) # three rows in K^2
    D1,D2=threshold(L1),threshold(L2)
    if not slopes:return (frozenset(exc) if exact else None),D1,D2
    P=next((tuple(v) for v in L2 if any(nz(p) for p in v)),None) if len(D2)==1 else None
    return (frozenset(exc) if exact else None),D1,D2,P

def model(A,C,X,Y,fix,basis,limit):
    K=list(range(10));pairs=[i for i in range(12) if i not in fix]
    J=sum(1<<pairs.index(i) for i in basis)
    data=[];EX=[]
    for D,G in ((A,X),(C,Y)):
        R=tuple(map(tuple,D[[i for i in pairs if i<11]].tolist()));new=None
        if 11 in pairs:
            if len(G)==2:new=G
            else:R=R+(G[0],)
        S0=[];e=set()
        for m in range(0,limit+1):
            for S in combinations(K,m):
                B=contraction(R,S,new)
                if B is None:continue
                N,D1,D2=B;mask=sum(1<<i for i in S)
                for e0 in D2+D1:e.update(e0)
                if N is not None:e.update(N)
                S0.append((mask,N,D1,D2))
        data.append(S0);EX.append([None]+sorted(e))
    rem=[]
    for ex in product(*EX):
        LOW=[[],[]];HIGH=[[],[]]
        for j in range(2):
            f=ex[j]
            for mask,N,D1,D2 in data[j]:
                r1=max([0]+[k+1 for k,d in enumerate(D1) if f not in d])
                r2=max([0]+[k+1 for k,d in enumerate(D2) if f not in d])
                if r2:LOW[j].append((mask,r2))
                if N is not None and f not in N:
                    rk=mask.bit_count()-max(r1,(mask&J).bit_count())
                    if rk<2:HIGH[1-j].append((mask,rk))
        D=[exact_side(LOW[j],HIGH[j]) for j in range(2)]
        if all(z['possible'] for z in D):rem.append(dict(exceptions=ex,certificate=D))
    return rem

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=5);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for q in json.loads(Path(f).read_text()):segre[q['id']]=q
    o=[]
    for r in json.loads(Path('C-FMM-79-HK-coalesced-refined.json').read_text()):
        if not r['remaining']:continue
        id,rect=r['id'],r['rect'];g=segre[id]['rectangles'][rect]
        A,C=(np.array(base[id][k],dtype=int) for k in ('A','C'))
        Ct=C.reshape(11,2,3).transpose(0,2,1).reshape(11,6)
        X=[tuple(map(sympify,g['A'][i])) for i in r['Aindices']]
        Y=[tuple(map(sympify,g['C'][i])) for i in r['Cindices']]
        Y=[tuple(v[3*b+a] for a,b in product(range(3),range(2))) for v in Y]
        for b in sorted(set(tuple(z['basis']) for z in r['remaining'])):
            S=model(A,Ct,X,Y,r['fix'],b,a.limit)
            o.append(dict(id=id,rect=rect,Aindices=r['Aindices'],Cindices=r['Cindices'],fix=r['fix'],basis=b,remaining=S))
            print(id,rect,r['fix'],b,len(S),flush=True)
            Path(a.out).write_text(json.dumps(o,indent=2))
