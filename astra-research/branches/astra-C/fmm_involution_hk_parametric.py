"""Finite projective certificates in a parameter for the three-support HK extension.

All ranks and polynomial tests are exact over Q(t). A cut with its exception
polynomials is still valid at every t not a root (no numerical extrapolation).
Removing bad cuts at each exceptional root gives a safe exact specialization.
"""
import argparse,glob,json
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import numpy as np
from sympy import Matrix, Poly, symbols, gcd as pgcd, QQ
from fmm_involution_hk_circuit import dense_source,all_circuits
from fmm_involution_hk_support import exact_side,get_space,possible_support
X=symbols('tau')

def nz(P):return any(P)
def trim(P):
    P=tuple(P)
    while len(P)>1 and not P[-1]:P=P[:-1]
    return P
def add(A,B):return trim((a+b for a,b in zip(A,B)))
def sub(A,B):return trim((a-b for a,b in zip(A,B)))
def mulLin(a,b,c,d):return (a*c,a*d+b*c,b*d)
def dot(a,b):return sum(x*y for x,y in zip(a,b))

@lru_cache(maxsize=16384)
def common_factors(Ps):
    g=Poly.from_list(list(Ps[0][::-1]),gens=X,domain=QQ)
    if g.degree()<=0:return frozenset()
    for P in Ps[1:]:
        g=pgcd(g,Poly.from_list(list(P[::-1]),gens=X,domain=QQ))
        if g.degree()<=0:return frozenset()
    out=[]
    for f,m in g.factor_list()[1]:
        t=tuple(map(str,f.monic().all_coeffs()[::-1]))
        if t!=('0','1'):out.append(t) # tau=0 omitted from the circuit family.
    return frozenset(out)

def cut(R,S,new):
    new0,new1=new
    N=get_space(tuple(R[i] for i in range(9) if i not in S))[1]
    U=[]
    if 9 in S:U=[(v,(0,)*6) for v in N]
    else:
        vals=[(dot(v,new0),dot(v,new1)) for v in N]
        pp=next((i for i,a in enumerate(vals) if nz(a)),None)
        if pp is None:U=[(v,(0,)*6) for v in N]
        else:
            a,b=vals[pp];w=N[pp]
            for i,((c,d),v) in enumerate(zip(vals,N)):
                if i==pp:continue
                U.append((tuple(a*x-c*y for x,y in zip(v,w)),tuple(b*x-d*y for x,y in zip(v,w))))
    if not U:return 0,frozenset(),frozenset()
    exc=set()
    for i in S:
        if i==9:
            ps=[trim((dot(a,new0),dot(a,new1)+dot(b,new0),dot(b,new1))) for a,b in U]
        else:ps=[trim((dot(a,R[i]),dot(b,R[i]))) for a,b in U]
        ps=tuple(sorted(set(P for P in ps if nz(P))))
        if not ps:return 0,frozenset(),frozenset()
        exc.update(common_factors(ps))
    def mins(a,b):
        for i,j in combinations(range(3),2):
            k,l=2*i,2*j
            f=sub(mulLin(a[k],b[k],a[l+1],b[l+1]),mulLin(a[l],b[l],a[k+1],b[k+1]))
            if nz(f):yield f
    ps=set()
    for a,b in U:ps.update(mins(a,b))
    for (a,b),(c,d) in combinations(U,2):ps.update(mins(tuple(x+y for x,y in zip(a,c)),tuple(x+y for x,y in zip(b,d))))
    e=frozenset(exc)
    if not ps:return 1,e,e
    return 2,e,e|common_factors(tuple(sorted(ps)))

def exclusions(A,C,fixed,support,side,limit=4):
    p=[i for i in range(12) if i not in fixed]
    K=list(range(10));assert p[-1]==11
    J={p.index(i) for i in support};assert len(J)==3
    # T_11 varies through T_i + tau T_j; signed c_j (or a_j) is recovered from the unit sample.
    i,j,k=support
    if side=='X':
        A0=tuple(map(tuple,A[p].tolist()))
        C0=tuple(map(tuple,C[p[:-1]].reshape(9,2,3).transpose(0,2,1).reshape(9,6).tolist()))
        B=C[[i,k]].reshape(2,2,3).transpose(0,2,1).reshape(2,6)
        var=tuple(B[0].tolist()),tuple((B[1]-B[0]).tolist())
        sequences=(A0,C0);variable=1
    else:
        C0=tuple(map(tuple,C[p].reshape(10,2,3).transpose(0,2,1).reshape(10,6).tolist()))
        A0=tuple(map(tuple,A[p[:-1]].tolist()))
        var=tuple(A[i].tolist()),tuple((A[k]-A[i]).tolist())
        sequences=(A0,C0);variable=0
    if any(get_space(Q)[0] for Q in sequences):
        return dict(generic='unsat',exception_count=0,special_u=[],reason='even space has rank<6 identically',limit=limit)
    lo=[[],[]];hi=[[],[]];exceptions=set()
    for v,R in enumerate(sequences):
        for m in range(1,limit+1):
            for S in combinations(K,m):
                if v==variable:r,E1,Er=cut(R,S,var)
                else:r=possible_support(R,S);E1=Er=frozenset()
                if not r:continue
                mask=sum(1<<i for i in S)
                c=len(J.intersection(S))
                lo[v].append((mask,1,E1))
                if r==2:lo[v].append((mask,2,Er))
                # Even if the rank drops at a specialization, the three independent
                # circuit columns still give a valid upper cut as soon as the support lives.
                for rr,E in ((max(1,c),E1),(max(r,c),Er)):
                    if m-rr>=2:continue
                    hi[1-v].append((mask,m-rr,E))
                    exceptions.update(E)
                exceptions.update(Er)
    def finite(f):
        ans=[]
        for v in (0,1):
            l=[(m,r) for m,r,E in lo[v] if f not in E]
            h=[(m,r) for m,r,E in hi[v] if f not in E]
            ans.append(exact_side(l,h))
        return ('sat' if all(x['possible'] for x in ans) else 'unsat'),ans
    generic,D=finite(None)
    special=[]
    if generic=='unsat':
        for f in sorted(exceptions):
            ss,_=finite(f)
            if ss=='sat':special.append(f)
    return dict(generic=generic,exception_count=len(exceptions),special_u=special,limit=limit,dsu=D)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--limit',type=int,default=4)
    P.add_argument('--cases',type=int,default=360);P.add_argument('--start',type=int,default=0);a=P.parse_args()
    names=sorted(glob.glob('../../../.local/ref/FastMatrixMultiplication/schemes/**/2x2x3_m11*.json',recursive=True))
    out=[];i=0
    for f in names:
        A,Y,C,_=dense_source(f)
        for side,support,U,V,W,t in all_circuits(A,Y,C):
            for fix in combinations([i for i in range(12) if i not in support],2):
                k=i;i+=1
                if k<a.start:continue
                if k>=a.start+a.cases:break
                res=exclusions(U,W,fix,support,side,a.limit)
                out.append(dict(src=Path(f).name,side=side,support=support,fix=fix,result=res))
                if len(out)%20==0:print(len(out),sum(x['result']['generic']=='unsat' for x in out),sum(bool(x['result']['special_u']) for x in out),flush=True)
                Path(a.out).write_text(json.dumps(out,indent=2))
    print(len(out),sum(x['result']['generic']=='unsat' for x in out),sum(bool(x['result']['special_u']) for x in out))
