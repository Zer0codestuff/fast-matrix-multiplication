"""Recover orbit coefficients of the remaining A-pair relation from exact numeric kernels."""
from collections import defaultdict, Counter
from functools import lru_cache as memo
from fractions import Fraction as F
from pathlib import Path
import json,sys
from C22_symbolic_six import K,m,zero,one,E_labels,E_symbolic,basis_pivots,Joint,coords,co,decode,C,eval_at,canonical
from C22_symbolic_ghost import psi,C_adjusted
from C22_six_cut_parametric import labels
from C22_pair_optimize import external_scan,wire_read
from lita_exact_block_rank import dense

def as_tuple(x):return tuple(map(as_tuple,x)) if isinstance(x,list) else x

def run(n):
    d=n//2;DL=json.load(open(C/'C-FMM-26-symbolic-six-k3.json'))['deaths'];DEAD={as_tuple(q) for q,ax,w in DL};LAB=E_labels(d);A=labels(d);
    excluded={A['B',r,j] for r in (0,2,3) for j in [14,16,15,23,0]}|{A['E',1,4,j] for j in (5,9)}
    ids=[i for i,l in enumerate(LAB) if i not in excluded and E_symbolic(l,d) not in DEAD];K0=[k for k in range(n) if k not in [d+2,d+3,d,2,3,0]];n0=len(K0)
    W=list(C.glob(f'{n0}x{n}x{n}_m*_C22_axis2_'+('joint3-Cfirst' if n==28 else 'jointN32-Cfirst')+'_Q.txt.gz'));assert len(W)==1,W
    dims,D=wire_read(W[0]);assert len(D)==len(ids)+12,(len(D),len(ids));X,Y,Z=external_scan(W[0],D);x,=X;assert all(i<len(ids) for i in x),(len(x),[(i,str(v)) for i,v in x.items() if i>=len(ids)])
    q=14;l,r=basis_pivots(q,3);J=Joint([E_symbolic(E_labels(q)[i],q) for i in r],2)
    def role(j):
        if j==d:return -1
        if j==d-1:return 5
        if j<5:return j
        return j+1
    def coord(j):u,v=divmod(j,d);return (u,role(v))
    @memo(None)
    def coef(ax,t,u,v):
        t,u,v=canonical(t,u,v)
        X=co(0,1,t,u,v) if ax==1 else C_adjusted(J,t,u,v)
        k=eval_at(X,d-6);return F(int(k.numerator),int(k.denominator))
    ans=defaultdict(set);support=Counter();targetIDs=[];W0=defaultdict(Counter);
    for i,val in x.items():
        orig=ids[i];T=LAB[orig];t=T[0],tuple(map(role,T[1])),T[2][0];B=D[i][2];C0=D[i][3]
        k,v=B[:2];u0,w0=divmod(k,n);qB=coef(1,t,coord(u0),coord(w0))/v
        k,v=C0[:2];u0,w0=divmod(k,n0);qC=coef(2,t,coord(u0),coord(K0[w0]))/v;assert qB and qC,(orig,T)
        p=E_symbolic(T,d);ans[p].add(val/(qB*qC));support[p]+=1;W0[p][str(val/(qB*qC))]+=1
    unequal=[(p,dict(W0[p])) for p,Q in ans.items() if len(Q)>1];all0=Counter(E_symbolic(LAB[i],d) for i in ids);partial=[(p,s,all0[p]) for p,s in support.items() if s!=all0[p]];
    out=dict(n=n,file=W[0].name,terms=len(x),orbits=len(ans),unequal=unequal,partial=partial,coeffs=[(p,str(next(iter(v)))) for p,v in sorted(ans.items()) if len(v)==1],polarity=[(k,str(v)) for k,v in sorted(x.items())[:12]])
    (C/f'C-FMM-26-mine-A-n{n}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k not in ('coeffs','partial','unequal') else len(v) for k,v in out.items()},flush=True)

if __name__=='__main__':
    for n in sys.argv[1:]:run(int(n))
