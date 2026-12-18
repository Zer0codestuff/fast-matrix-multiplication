"""Materialize proven C/A symbolic gauges on verified sparse schemes, exactly."""
from collections import Counter
from functools import lru_cache as memo
from fractions import Fraction as F
import json,sys
from pathlib import Path
from sympy import sympify
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,C,eval_at,canonical
from C22_symbolic_ghost import psi,C_adjusted
from C22_six_cut_parametric import labels
from C22_symbolic_mine_A import as_tuple
from C22_pair_optimize import wire_read,check,apply
from lita_exact_block_rank import dense,write

def rational(q):return F(int(q.numerator),int(q.denominator))

def run(n,path,stop):
    ds,dat=wire_read(path);d=n//2;DL=json.load(open(C/'C-FMM-26-symbolic-six-k3.json'))['deaths'];DEAD={as_tuple(q) for q,ax,w in DL};LAB=E_labels(d);A=labels(d);
    excluded={A['B',r,j] for r in (0,2,3) for j in [14,16,15,23,0]};ids=[i for i,l in enumerate(LAB) if i not in excluded and E_symbolic(l,d) not in DEAD]+list(range(-1,-13,-1));K0=[k for k in range(n) if k not in [d+2,d+3,d,2,3,0]];n0=len(K0)
    assert len(ids)==len(dat),(len(dat),len(ids));
    q=14;l,r=basis_pivots(q,3);BF=E_labels(q);J=[Joint([E_symbolic(BF[i],q) for i in p],ax) for ax,p in [(0,l),(2,r)]];
    def role(j):
        if j==d:return -1
        if j==d-1:return 5
        if j<5:return j
        return j+1
    def coord(j):u,v=divmod(j,d);return (u,role(v))
    def slot(i):
        T=LAB[i];return T[0],tuple(map(role,T[1])),T[2][0]
    @memo(None)
    def coef(ax,t,u,v,stage):
        t,u,v=canonical(t,u,v)
        z=co(0,1,t,u,v) if ax==1 else J[0].linear(t,u,v) if ax==0 else C_adjusted(J[1],t,u,v) if stage==2 else J[1].linear(t,u,v)
        return rational(eval_at(z,d-6))
    def scale(ax,T,wire,stage):
        k,v=wire[:2];u,w=divmod(k,n0 if ax==2 else n)
        U=coord(K0[u] if ax==0 else u);V=coord(K0[w] if ax==2 else w)
        r=coef(ax,T,U,V,stage);assert r,(ax,T,U,V)
        return r/v
    cert=[]
    for ax in (2,0):
        if ax==0 and stop==1:break
        if ax==2:
            @memo(None)
            def coefficient(T):return rational(eval_at(psi(T),d-6))
        else:
            cert_path=C/'C-FMM-26-symbolic-A-kernel.json'
            if cert_path.exists():
                R=json.loads(cert_path.read_text());W={as_tuple(p):rational(eval_at(K.from_expr(sympify(v)),d-6)) for p,v in R['coeffs']}
            else:
                from C22_symbolic_A_kernel import coefs
                W={p:rational(eval_at(v,d-6)) for p,v in coefs().items()}

        V={};pivot=ids.index(A['E',1,4,5 if ax==2 else 4]);b,c=(ax+1)%3,(ax+2)%3
        for i,j in enumerate(ids):
            if j<0:continue
            T=slot(j);x=coefficient(T) if ax==2 else W.get(E_symbolic(LAB[j],d),0)
            if x:V[i]=x*scale(b,T,dat[i][b+1],2 if ax==0 else 0)*scale(c,T,dat[i][c+1],2 if ax==0 else 0)
        check(dat,ax,V);res,dead=apply(dat,ax,[V],[pivot]);gone=set(dead);cert.append(dict(axis=ax,pivot_index=pivot,pivot_id=ids[pivot],relation_terms=len(V),dead_ids=[ids[i] for i in dead],rank=len(res)));print(cert[-1],flush=True);
        ids=[j for i,j in enumerate(ids) if i not in gone];dat=res
    out=C/f'{n0}x{n}x{n}_m{len(dat)}_C22_symbolic_gauges{stop}_Q.txt.gz';
    if not out.exists():write(out,ds,dat)
    report=dict(n=n,input=path.name,output=out.name,steps=cert)
    (C/f'C-FMM-26-symbolic-gauges-n{n}-k{stop}.json').write_text(json.dumps(report,indent=2)+'\n');print(report,flush=True)

if __name__=='__main__':run(int(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
