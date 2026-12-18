"""Can a B-style trace-irrelevant completion kill a quadratic/cubic term orbit?"""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import product
from functools import lru_cache as memo
from pathlib import Path
from time import perf_counter
from sympy import Matrix
import os,sys,json
from scout_E28_with_B_oblique_crop import B,HERE,circuit,apply
from complete_fmm_crop import rows
from finite_e20_d13_orbit_kernel import marked,axes


def basis(V):
    B={};U=[]
    for i,rec in enumerate(V):
        x=reduce(B,rec)
        if x:
            h=min(x);c=x[h];B[h]={j:v/c for j,v in x.items()};U.append(i)
    return B,U

def reduce(B,x):
    x=dict(x)
    for h,v in sorted(B.items()):
        q=x.get(h,F(0))
        if q:apply(v,-q,x)
    return x

def run(d=19):
    t0=perf_counter();cwd=Path.cwd();os.chdir(B)
    try:ra=circuit(d,variant='e20',meta=True)
    finally:os.chdir(cwd)
    s,T,O,W,sy,fr,tags=ra;a,b,c=s;assert axes(d)[0][0]==(0,0);G={t:i for i,t in enumerate(tags)};Cr=rows(T[2]);Ar=rows(T[0]);
    def fixed(i):return {j//a:x for j,x in Cr(O[2][i]).items() if j%a==0}
    D=json.load(open(B/'E20-COMPLETION-STRUCTURE-d19.json'));assert d==19
    P=[G[k,tuple(V),s] for k,V,s in D['protected_basis']];P0=[fixed(i) for i in P]
    H,I=basis(P0);assert len(I)==6
    Raw=defaultdict(list)
    for i,t in enumerate(tags):
        key,n=marked(t,d,0);Raw[key].append(i)
    out={};detail=[]
    for key,J in sorted(Raw.items()):
        i=J[0];k,V,b0=key;deg=len({j for j in V if j>=6});
        if deg<2:continue
        A=Ar(O[0][i]);X=fixed(i);A0={j:x for j,x in A.items() if j//b!=0}
        S=reduce(H,X);name='empty A' if not A0 else 'λ zero' if not X else 'λ constrained' if not S else 'free λ'
        out[deg,name]=out.get((deg,name),0)+1
        if S:detail.append(dict(tag=key,physical=tags[i],lambda_support=len(X),remaining_lambda=len(S),orbit=len(J),a0_live=bool(A0)))
    print(dict(out),'seconds',round(perf_counter()-t0,1),flush=True);print(detail,flush=True)
    (HERE/f'E20-B1-higher-orbit-crop-screen-d{d}.json').write_text(json.dumps(dict(d=d,protected_rank=len(I),statuses=[(*k,v) for k,v in out.items()],free_candidates=detail),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 19)
