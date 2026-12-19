"""Small residual ideals after uniform Koszul pivots for remaining Ballard nonuplets."""
import sys,argparse,math
from pathlib import Path
from itertools import product,combinations,permutations
import random
from fractions import Fraction
from sympy import symbols,Poly, groebner, Matrix, Rational
from fmm_ballard_standard_cyclic_two_fixed import seed
import numpy as np
import json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--source',required=True)
P.add_argument('--uniform',required=True);P.add_argument('--unit')
P.add_argument('--max-input',type=int,default=30);P.add_argument('--maxdefect',type=int,default=4);P.add_argument('--samples',type=int,default=2500);P.add_argument('--run-cases',default='*');P.add_argument('--tries',type=int,default=3)
P.add_argument('--max-degree',type=int,default=4);P.add_argument('--max-dim',type=int,default=7)
a=P.parse_args()
sys.argv=[__file__,'--source',a.source,'--out',a.out,'--max-dim',str(a.max_dim)]
from fmm_Ballard_eight_uniform import make,matrix,cases,charts,mrank,axpy
sys.argv=[__file__,'--out',a.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import solve as solve_unit
J=json.loads(Path(a.uniform).read_text());Zpre=json.loads(Path(a.unit).read_text()) if a.unit else {}
D={}
X=[(id0,z) for id0,z in J.items() if z and not any('certificate'in r for r in z) and
      not any('unit_certificate'in r for r in Zpre.get(id0,[]))]
def order(A):
    return min((d['limit']-d.get('unit_pivots',d['pivots']),len(d['K'])*len(d['V']),d['limit']) for d in A) if A else (100,100,100)
X.sort(key=lambda t:order(t[1]+Zpre.get(t[0],[])));X=[p for p in X if a.run_cases=='*' or p[0] in a.run_cases.split(',')];rng=random.Random(525)
def compute(R,defect,pivs,maxdeg):
    D={};X=[i for i,R0 in enumerate(R) if R0]
    def add(t,idx):
        if not t:return
        deg=max(sum(e) for e in t)
        if deg>maxdeg:return
        q=t[max(t)];key=tuple(sorted((e,c/q) for e,c in t.items()))
        if key not in D:D[key]=[idx,str(q)]
    if defect==1:
        for i in X:
            for j,q in R[i].items():add(q,[i,j])
    elif defect==2:
        for i,j in combinations(X,2):
            A,B=R[i],R[j]
            for k,l in combinations(sorted(A.keys()|B.keys()),2):
                t=axpy({},A.get(k,{}),B.get(l,{}))
                t=axpy(t,{q:-v for q,v in A.get(l,{}).items()},B.get(k,{}))
                add(t,[i,j,k,l])
    else:
        Y=sorted(set.union(*(set(R[i]) for i in X)))
        if min(len(X),len(Y))<defect:return D
        P=[(pi,1-2*(sum(pi[i]>pi[j] for i,j in combinations(range(defect),2))%2)) for pi in permutations(range(defect))]
        if math.comb(len(X),defect)*math.comb(len(Y),defect)<=a.samples:
            pairs=list(product(combinations(X,defect),combinations(Y,defect)))
        else:
            pairs=[]
            for i in range(2*a.samples):
              U=tuple(sorted(rng.sample(X,defect)))
              cols=sorted(set.union(*(set(R[i]) for i in U)))
              if len(cols)>=defect:pairs.append((U,tuple(sorted(rng.sample(cols,defect)))))
            pairs=list(dict.fromkeys(pairs))
        def score(z):
            U,V=z;part=[len(R[i].get(j,{})) for i in U for j in V];return (sum(part),max(part))
        pairs.sort(key=score)
        zz=next(iter(next(iter(R[i].values())) for i in X));zero=(0,)*len(next(iter(zz)))
        for U,V in pairs[:a.samples]:
            v0={}
            for pi,sg in P:
                terms=[R[u].get(V[pi[j]],{}) for j,u in enumerate(U)]
                if any(not e for e in terms):continue
                if any(min(sum(e) for e in w)>maxdeg for w in terms):continue
                q={zero:Fraction(sg)}
                for e in sorted(terms,key=len):q={i:-w for i,w in axpy({},q,e).items()}
                v0=axpy(v0,{zero:Fraction(-1)},q)
            if v0:add(v0,[list(U),list(V)])
    return D
def expr(Q,x):
    return sum(v*math.prod(p**k for p,k in zip(x,e) if k) for e,v in Q)
def forced_values(gs,x):
    val={}
    while len(val)<len(x):
      progress=False
      subs=[g.subs(val).expand() for g in gs]
      for u in x:
        if u in val:continue
        uni=[Poly(g,u,domain='QQ') for g in subs if g.free_symbols=={u}]
        if not uni:continue
        h=uni[0]
        for j in uni[1:]:h=h.gcd(j)
        h=h.sqf_part()
        if h.degree()==1:
            val[u]=-h.nth(0)/h.nth(1)
            progress=True
      if not progress:return None
    if any(g.subs(val)!=0 for g in gs):return None
    return [str(val[u]) for u in x]
for ix,Z in X[:a.max_input]:
    O=[]
    ids,goal=cases[int(ix)]
    R=sorted(Z+Zpre.get(ix,[]),key=lambda d:(d['limit']-d.get('unit_pivots',d['pivots']),len(d['K'])*len(d['V']),d['limit']))
    seen=set()
    for r in R:
        k,m,p,K,V,limit=[r[q] for q in ('kind','mode','p','K','V','limit')]
        sig=m,k,tuple(K),tuple(V)
        if sig in seen:continue
        seen.add(sig)
        if len(seen)>a.tries:break
        T,B=make(ids,m,k)
        ops,szz,R0,C,Z=max((solve_unit(*matrix(T,K,V,False,p),seed=285+i,limit=limit,variant=i%3,method=1) for i in range(3)),key=lambda t:t[1])
        rr=dict(ids=ids,mode=m,kind=k,kept=V,chart=K,uniform_rank=szz,upper_rank=limit-1,span_deficit=limit-szz)
        if szz==limit:rr.update(unit_certificate=ops,basis=B)
        elif szz>=limit-a.maxdefect:
            EE=compute(R0,limit-szz,ops,a.max_degree);x=symbols('a:'+str(len(Z)))
            short=sorted(EE,key=lambda q:(max(sum(e) for e,_ in q),len(q),q))[:150]
            G=groebner([expr(e,x) for e in short],*x,domain='QQ')
            dd=[str(g) for g in G];rr.update(equations=len(EE),groebner=dd)
            vv=forced_values(list(G),x) if dd!=['1'] else None
            if dd==['1'] or vv is not None:
                rr.update(unit_certificate=ops,basis=B,minor_equations={str(expr(e,x)):EE[e] for e in short})
                if vv is not None:rr['forced_value']=vv
        O.append(rr)
        print(ix,{k:v for k,v in rr.items() if k not in ('unit_certificate','basis','minor_equations')},flush=True)
        if 'unit_certificate'in rr:break
    D[ix]=O;Path(a.out).write_text(json.dumps(D,default=str,indent=2))
