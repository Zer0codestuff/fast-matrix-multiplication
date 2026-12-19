"""Simultaneous 101-even slice obstruction: 3 diagonal basis products and at most 2 others."""
import argparse,glob,json
from itertools import combinations
from functools import lru_cache
from pathlib import Path
from sympy import Matrix,Poly,QQ,symbols,expand,sympify
from fmm_involution_hk_parametric import common_factors
T=symbols('tau')

def denorm(P):return tuple(Poly(P,T,domain=QQ).nth(i) for i in range(3))
def mul(a,b):return tuple(a*x for x in b)
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def zero(a):return not any(a)
def go(Y,J,fix,tau):
    pairs=[i for i in range(12) if i not in fix]
    outside=tuple(i for i in pairs if i not in J);assert len(outside)==7 and len(J)==3
    vals=[tau[j] for j in J];D=expand(vals[0]*vals[1]*vals[2])
    if not D:return dict(status='not a 3-pair circuit')
    ys={j: tuple(mul(-v,denorm(expand(vals[(i+1)%3]*vals[(i+2)%3]))) for v in Y[j]) for i,j in enumerate(J)}
    Cs=[]
    for m in range(3):
        for O in combinations(outside,m):
            N=Matrix([list(Y[j]) for j in outside if j not in O]).nullspace()
            if not N:continue
            R=[]
            for L in combinations(J,3-m):
                RR=[]
                for w in N:
                    a=tuple(w)
                    for k in L:
                        C=[mul(x,y) for x,y in zip(w,ys[k])]
                        b=tuple(map(sum,zip(*C)))
                        RR.append((a,b))
                R.append(tuple(RR))
            if R:Cs.append(tuple(R))
    def solve(mod):
        E=set();memo=set();calls=0
        def rem(v):
            if mod is None:return v
            if len(mod)==2:
                p=-mod[0]
                return (v[0]+v[1]*p+v[2]*p*p,0,0)
            p,q=mod[:2];return (v[0]-p*v[2],v[1]-q*v[2],0)
        def dfs(i,B):
            nonlocal calls
            calls+=1
            if i>=len(Cs):return B
            k=(i,B)
            if k in memo:return None
            memo.add(k)
            for R in Cs[i]:
                A=list(B);fails=False
                for a,b in R:
                    b=rem(b)
                    for x,L,Q in A:
                        v=a[x]
                        if v:a=sub(a,mul(v,L));b=sub(b,mul(v,Q))
                    x=next((k for k,j in enumerate(a) if j),None)
                    if x is None:
                        if zero(b):continue
                        if mod is None:E.update(common_factors((b,)))
                        fails=True;break
                    g=1/a[x];a=mul(g,a);b=mul(g,b)
                    for k,(j,L,Q) in enumerate(A):
                        v=L[x]
                        if v:A[k]=(j,sub(L,mul(v,a)),sub(Q,mul(v,b)))
                    A.append((x,a,b));A.sort()
                if not fails:
                    z=dfs(i+1,tuple(A))
                    if z is not None:return z
            return None
        r=dfs(0,())
        return (r is not None),E,calls
    h,E,calls=solve(None)
    extra=[]
    for f in sorted(E):
        p=tuple(map(sympify,f));d=Poly(D,T,domain=QQ)
        if not d.rem(Poly(sum(v*T**k for k,v in enumerate(p)),T,domain=QQ)).as_expr():continue
        ok,_,cnt=solve(p);extra.append(dict(poly=f,possible=ok,branches=cnt))
    return dict(generic_possible=h,branches=calls,cuts=len(Cs),exceptions=extra)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    base=json.loads(Path('C-FMM-78-HK-coalescence-exact-seeds.json').read_text())
    segre={}
    for f in sorted(glob.glob('C-FMM-78-HK-coalescence-segre-*.json')):
        for q in json.loads(Path(f).read_text()):segre[q['id']]=q
    o=[]
    for d in json.loads(Path('C-FMM-80-HK-coalesced-all-contraction-dimensions.json').read_text()):
        if not d['remaining']:continue
        id,rect=d['id'],d['rect'];g=segre[id]['rectangles'][rect]
        Y=[tuple(map(sympify,r)) for r in base[id]['Y']]+[(0,)*4]
        I,J=d['Aindices'],d['Cindices']
        assert len(I)==1 or len(J)==1
        L=[(u,v,(1,T)[i]*(1,T)[j]) for (i,u),(j,v) in [(p,q) for p in enumerate(I) for q in enumerate(J)]]
        tau=[expand(sum(c*sympify(g['coeffs'][len(g['C'])*i+j][k]) for i,j,c in L)) for k in range(11)]+[-1]
        r=go(Y,d['basis'],d['fix'],tau)
        o.append(dict(id=id,rect=rect,fix=d['fix'],basis=d['basis'],result=r))
        print(id,rect,d['fix'],r,flush=True)
        Path(a.out).write_text(json.dumps(o,indent=2))
