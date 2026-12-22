#!/usr/bin/env python3
"""Polar-output code relaxation for functional quadratic 3x3 matrix multiplication over F2."""
import argparse, time,json
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Cadical195

def rank(x):
    basis={}
    for i in range(3):
        v=(x>>(3*i))&7
        while v:
            k=v.bit_length()
            if k not in basis:basis[k]=v;break
            v^=basis[k]
    return len(basis)
R=[rank(x) for x in range(512)]
def add_xor(s,a,b,c): # c = a xor b
    for cl in [[-a,-b,-c],[-a,b,c],[a,-b,c],[a,b,-c]]:s.add_clause(cl)
def solve(r,budget):
    tm=time.monotonic();pool=IDPool()
    with Cadical195() as s:
        x=[[pool.id(("x",i,b)) for b in range(9)] for i in range(r)]
        # First slot may be chosen rank one by the invertible-slice weight average.
        if r==16:
            for j in range(9):s.add_clause([x[0][j] if j==0 else -x[0][j]])
        for i in range(r):s.add_clause(x[i])
        # Lex order slots 1..r-1; a separate optional first slot is fixed above.
        for i in range(1,r-1):
            flags=[]
            for j in range(8,-1,-1):
                s.add_clause(flags+[-x[i][j],x[i+1][j]])
                f=pool.id(("fl",i,j));add_xor(s,x[i][j],x[i+1][j],f);flags.append(f)
        if r==16:
            flags=[]
            for i in range(1,r):
                hi=pool.id(("hi",i)); hi2=pool.id(("hi2",i));flags += [hi,hi2]
                for code in range(1,512):
                    neq=[-x[i][b] if (code>>b)&1 else x[i][b] for b in range(9)]
                    if R[code]>=2:s.add_clause(neq+[hi])
                    if R[code]==2:s.add_clause(neq+[hi2])
            for cl in CardEnc.atmost(flags,3,vpool=pool).clauses:s.add_clause(cl)
        # Exact vector parity, shared prefix DAG (one chain per slot).
        par=[]
        for i in range(r):
            p={1<<b:v for b,v in enumerate(x[i])}
            for z in range(1,512):
                if z in p:continue
                l=z&-z
                out=pool.id(("p",i,z));add_xor(s,p[l],p[z^l],out);p[z]=out
            par.append(p)
        for z in range(1,512):
            required=3*R[z]
            for cl in CardEnc.atleast([p[z] for p in par],required,vpool=pool).clauses:s.add_clause(cl)
        print("r",r,"variables",s.nof_vars(),"clauses",s.nof_clauses(),"setup",time.monotonic()-tm,flush=True)
        s.conf_budget(budget);ans=s.solve_limited()
        print("status",ans,s.accum_stats(),"seconds",time.monotonic()-tm,flush=True)
        if not ans:return {"r":r,"status":ans}
        tr={v for v in s.get_model() if v>0}
        code=[sum(1<<j for j in range(9) if x[i][j] in tr) for i in range(r)]
        assert all(sum((c&z).bit_count()%2 for c in code)>=3*R[z] for z in range(1,512))
        return {"r":r,"status":ans,"codes":code}

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("r",type=int);ap.add_argument("--budget",type=int,default=80000);a=ap.parse_args()
    print(json.dumps(solve(a.r,a.budget)),flush=True)

