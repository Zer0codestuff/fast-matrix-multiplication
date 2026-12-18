"""Exact generic-curve screen for the Hadamard transition with free slope tau."""
from itertools import product,combinations
from pathlib import Path
from functools import lru_cache
import argparse,json
import sympy as sp
from fmm_v4_eight_gradezero_seed import seed,G
from fmm_v4_exact_prefix_pure import run,g,C
tau=sp.symbols('tau',nonzero=True)
def polys(x):return sp.fraction(sp.cancel(x))[0]
def primitive(poly,t):
    p=sp.Poly(poly,t,tau,domain=sp.QQ)
    if not p:return p
    return p.monic()
def str_factors(x):
    return [str(f.monic().as_expr()) for f,e in sp.factor_list(x)[1] if f.total_degree()>0]
def params(Ms,t):
    D=set();den=set()
    for M in Ms:
      for x in M:
        p,q=sp.fraction(sp.cancel(x))
        den.update(str_factors(primitive(q,t)))
      for x in M:
        p=polys(x)
        if p:
          D.update(str_factors(primitive(p,t)))
          break
    return D,den

def support_check(Ms,W,J,fx,fy,Full,t,curve=None):
    if curve is not None:
        curve=primitive(curve,t)
    active=[];X=[];Y=[]
    def can(x):
        if curve is None:return polys(x)!=0
        return bool(primitive(polys(x),t).rem(curve))
    for M in Ms:
        ij=next(((i,j) for i,j in product(range(2),repeat=2) if can(M[i,j])),None)
        active.append(ij is not None)
        if ij is None:X.append(None);Y.append(None)
        else:
            i,j=ij;X.append(M[:,j]);Y.append(M[i,:].T)
    A=[sp.Matrix([u for q,u in enumerate(W[s][fx]) if G[fx,q]==0]) for s in J]
    B=[sp.Matrix([u for q,u in enumerate(W[s][fy]) if G[fy,q]==0]) for s in J]
    exceptional=set();survivor=[]
    @lru_cache(None)
    def full_minor(f,Can,Zero):
        cols=[sp.kronecker_product((B if f==0 else A)[i], (X if f==0 else Y)[i]) for i in Can]
        cols.extend(sp.kronecker_product((B if f==0 else A)[i],v) for i in Zero for v in (sp.Matrix([1,0]),sp.Matrix([0,1])))
        if not Can:return None
        M=sp.Matrix.hstack(*cols)
        if curve is None:
            # Numeric rational substitutions only pick a square minor. Its nonzero
            # numerator below is the exact witness, not a sampled conclusion.
            for T,K in ((2,3),(3,2),(5,7)):
                T1=M.subs({t:T,tau:K})
                try:r=tuple(T1.T.rref()[1])
                except Exception:continue
                if len(r)==len(cols):
                    p=primitive(polys(M[list(r),:].det()),t)
                    if p:return p
        for r in combinations(range(8),len(cols)):
            p=primitive(polys(M[list(r),:].det()),t)
            if p and (curve is None or p.rem(curve)):
                return p
        return None
    for k in range(2,len(J)+1):
      for S0 in combinations(range(len(J)),k):
       if sum(J[i] in Full for i in S0)<2:continue
       Can=tuple(i for i in S0 if active[i]);Zero=tuple(i for i in S0 if not active[i])
       for ori in product((0,1),repeat=len(Zero)):
        zs=tuple(tuple(i for i,q in zip(Zero,ori) if q==j) for j in (0,1))
        M=full_minor(0,Can,zs[0])
        if M is None: M=full_minor(1,Can,zs[1])
        if M is None:
            survivor.append([list(S0),list(ori)])
        else:
            if curve is None:exceptional.update(str_factors(M))
            else:
                F=sp.resultant(M.as_expr(),curve.as_expr(),t)
                assert F!=0
                exceptional.update(str_factors(primitive(F,t)))
    return survivor,exceptional

def grade_case(extra,pivot,a):
    R=run(extra,pivot,tau)[a]
    if not R['possible']:return []
    _,W,_=seed(extra,pivot,tau)
    j=C.index(a); f0=g(tuple(int(j==f) for f in range(3))).index(0)
    fx,fy=(f0+1)%3,(f0+2)%3;Full=set(range(4))-{pivot}
    D=R['det_symbolic'];PR=R['param_symbolic']
    results=[]
    for f,e in sp.factor_list(D)[1]:
        t,w=PR
        Q=sp.solve(f,w)
        if not Q: t,w=w,t;Q=sp.solve(f,w)
        if not Q and f.has(tau):continue
        for val in Q:
            Ms=[M.subs(w,val) for M in R['models']]
            ds,de=params(Ms,t)
            sg,ex=support_check(Ms,W,R['J'],fx,fy,Full,t)
            residue=[]; special=de.copy()
            for es in sorted(ds|ex):
                c=sp.sympify(es,locals={'tau':tau,str(t):t})
                if not c.has(t):special.add(es);continue
                s1,e1=support_check(Ms,W,R['J'],fx,fy,Full,t,c)
                if s1:residue.append(dict(curve=es,supports=s1))
                special|=e1
            r=dict(extra=extra,pivot=pivot,grade=a,branch=f'{w}={val}',generic=sg,curves=residue,
                   exceptional_tau=sorted(special))
            print(r,flush=True)
            results.append(r)
    return results

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--a',type=int,default=2)
    p.add_argument('--pivot',type=int)
    p.add_argument('--extra',type=int)
    p.add_argument('--include-row-pairs',action='store_true')
    p.add_argument('--out',required=True)
    arg=p.parse_args()
    res=[]
    pairs=((0,1),(2,3)) if arg.include_row_pairs else ((0,3),(1,2))
    for e,pivot in product(pairs,range(4)):
        if arg.pivot is not None and pivot!=arg.pivot:continue
        if arg.extra is not None and arg.extra!=e[0]:continue
        res+=grade_case(e,pivot,arg.a)
        Path(arg.out).write_text(json.dumps(res,indent=2))
