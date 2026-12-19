"""Exact projective-line propagation with parameter-dependent mixed directions."""
import argparse,glob,json
from functools import lru_cache
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import sympify,Poly,QQ
from fmm_involution_hk_support import indices
from fmm_involution_hk_parametric import common_factors,nz,X
from fmm_involution_hk_all_contraction_dimensions import contraction,add,mul

def neg(x):return tuple(-p for p in x)

@lru_cache(maxsize=50000)
def zero_at(p,f):
    if not nz(p):return True
    if f is None:return False
    return Poly.from_list(list(p[::-1]),X,domain=QQ).rem(Poly.from_list(list(map(sympify,f[::-1])),X,domain=QQ)).is_zero

def eq(x,y,f):
    return zero_at(add(mul(x[0],y[1]),neg(mul(x[1],y[0]))),f)

def search(low,high,slopes,f):
    F=0;bad=False;Co=[];nonzero=[];two=[]
    for S,r in high:
        if r<0:bad=True
        elif r==0:F|=S
        else:Co.append(S)
    for S,r in low:
        (nonzero if r==1 else two).append(S)
    if bad:return False,0
    sl=[(S,h) for S,h in slopes if not all(zero_at(p,f) for p in h)]
    H=1023^F;A=H;n=0
    while True:
        n+=1
        if not any(not(A&S) for S in nonzero) and not any((A&S).bit_count()<2 for S in two):
            c=[1<<i for i in range(10)]
            def merge(J):
                B=0
                for i in indices(J):B|=c[i]
                for i in indices(B):c[i]=B
            for S in Co:
                if (S&A).bit_count()>1:merge(S&A)
            good=True
            while True:
                labels={}
                for S,h in sl:
                    B=A&S
                    if not B:continue
                    p=c[next(indices(B))]
                    if B&~p:continue
                    if p in labels and not eq(labels[p],h,f):good=False;break
                    labels[p]=h
                if not good:break
                match=next(((j,k) for j,k in combinations(labels,2) if eq(labels[j],labels[k],f)),None)
                if match is None:break
                merge(match[0]|match[1])
            if good and not any(not(A&S&~c[next(indices(A&S))]) for S in two):
                return True,n
        if not A:break
        A=(A-1)&H
    return False,n

def model(A,C,new0,new1,fix,basis,limit):
    K=list(range(10));pairs=[i for i in range(12) if i not in fix]
    J=sum(1<<pairs.index(i) for i in basis)
    data=[];EX=[]
    for D,G in ((A,new0),(C,new1)):
        R=tuple(map(tuple,D[[i for i in pairs if i<11]].tolist()));new=None
        if 11 in pairs:
            if len(G)==2:new=G
            else:R=R+(G[0],)
        S0=[];e=set();labels=set()
        for m in range(0,limit+1):
            for S in combinations(K,m):
                B=contraction(R,S,new,slopes=True)
                if B is None:continue
                N,D1,D2,sl=B;mask=sum(1<<i for i in S)
                for e0 in D1+D2:e.update(e0)
                if N is not None:e.update(N)
                if sl:labels.add(sl)
                S0.append((mask,N,D1,D2,sl))
        for x,y in combinations(sorted(labels),2):
            z=add(mul(x[0],y[1]),neg(mul(x[1],y[0])))
            if nz(z):e.update(common_factors((z,)))
        for x in labels:e.update(common_factors(tuple(p for p in x if nz(p))))
        data.append(S0);EX.append([None]+sorted(e))
    rem=[];n=0
    for ex in product(*EX):
        LOW=[[],[]];HIGH=[[],[]];SL=[[],[]]
        for j in range(2):
            f=ex[j]
            for mask,N,D1,D2,sl in data[j]:
                r1=max([0]+[k+1 for k,d in enumerate(D1) if f not in d])
                r2=max([0]+[k+1 for k,d in enumerate(D2) if f not in d])
                if r2:LOW[j].append((mask,r2))
                if sl:SL[j].append((mask,sl))
                if N is not None and f not in N:
                    rk=mask.bit_count()-max(r1,(mask&J).bit_count())
                    if rk<2:HIGH[1-j].append((mask,rk))
        D=[search(LOW[j],HIGH[j],SL[j],ex[j]) for j in range(2)]
        if all(z[0] for z in D):rem.append(dict(exceptions=ex,counts=D))
        n+=1
    return rem,n

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=5);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for q in json.loads(Path(f).read_text()):segre[q['id']]=q
    o=[]
    for r in json.loads(Path('C-FMM-80-HK-coalesced-all-contraction-dimensions.json').read_text()):
        if not r['remaining']:continue
        id,rect=r['id'],r['rect'];g=segre[id]['rectangles'][rect]
        A,C=(np.array(base[id][k],dtype=int) for k in ('A','C'))
        Ct=C.reshape(11,2,3).transpose(0,2,1).reshape(11,6)
        U=[tuple(map(sympify,g['A'][i])) for i in r['Aindices']]
        V=[tuple(map(sympify,g['C'][i])) for i in r['Cindices']]
        V=[tuple(v[3*b+a] for a,b in product(range(3),range(2))) for v in V]
        S,N=model(A,Ct,U,V,r['fix'],r['basis'],a.limit)
        o.append(dict(id=id,rect=rect,fix=r['fix'],basis=r['basis'],remaining=S,total=N))
        print(id,rect,r['fix'],r['basis'],N,len(S),flush=True)
        Path(a.out).write_text(json.dumps(o,indent=2))
