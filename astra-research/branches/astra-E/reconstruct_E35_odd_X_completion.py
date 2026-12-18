"""Recover B-style odd defect free-column fill from explicitly selected source-pivot tags."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from time import perf_counter
import json,sys
from five_cut_transport import HERE,ROOT,construct
from verify_odd_LITA_uniform_orbit_samples import trace
from solve_B1_quadratic_orbit_completion import System
from scout_E28_with_B_oblique_crop import apply

def run(n):
    start=perf_counter();d=n//2;U=construct.read_lita(ROOT/'.local/ref/lita_odd.py',odd=True);U._check_dimension=lambda n:None;ctx=U._Coordinates(n);views=(U._View(ctx),)*3;P,Q=construct.odd_basis(n)
    L=[[(j,int(v)) for j,v in enumerate(r) if v] for r in P];K=[[(j,int(v)) for j,v in enumerate(r) if v] for r in Q];Z=json.load(open(HERE/f'E35-odd-boundary-completion-n{n}-adapted.json'));R=next(p for p in Z if p['anchor']==n-1 and p['partner']==0 and p['coefficient']=='1');ids=set(R['proposed_indices']);H=System();O=[];I=[];C=[];t0=0
    def lambda_beta(E):
        W=defaultdict(int)
        for i,w in E.items():
            a,b=divmod(i,n)
            for (u,p0),(v,q0) in product(L[a],K[b]):W[u*n+v]+=w*p0*q0
        Z={i//n:F(z) for i,z in W.items() if z and i%n==n-1};B={i//n*(n-1)+i%n:F(z) for i,z in W.items() if z and i%n!=n-1}
        return Z,B
    for X0,tags in trace(U,d):
        for g,E in zip(tags,X0(ctx,views),strict=True):
            if not all(E):continue
            j=t0;t0+=1
            if g[0]=='column' and g[2] in (0,3):continue
            h,W=lambda_beta(E[2]);C.append((g,h,W));
            if j not in ids:continue
            I.append(g)
            T=dict(W)
            for h0,w in h.items():T[h0*(n-1)]=T.get(h0*(n-1),F(0))+w
            r,why=H.add(h,{i:-q for i,q in T.items() if q},g);assert r==1,(g,why)
    assert len(I)==len(ids)
    F0=H.solution(n)
    for i,W in enumerate(F0):W[i*(n-1)]=W.get(i*(n-1),F(0))+1;F0[i]={i:q for i,q in W.items() if q}
    for g,h,W in C:
        Z=dict(W)
        for i,q in h.items():apply(F0[i],q,Z)
        if not Z:O.append(g)
    print(n,'selected labels',I,'killed count',len(O),'killed labels',O,'seconds',round(perf_counter()-start,1),flush=True)
    non=[]
    for a,b in zip(range(2,d-2),range(3,d-1)):
        def swap(i):
            if i>=2*d:return i
            q,v=divmod(i,d);return q*d+(b if v==a else a if v==b else v)
        def f(k):u,v=divmod(k,n-1);return swap(u)*(n-1)+swap(v)
        diff=sum(F0[swap(i)]!={f(k):w for k,w in x.items()} for i,x in enumerate(F0))
        if diff:non.append((a,b,diff))
    S=dict(N=n,d=d,axis=0,deleted_coordinate=n-1,source_shape=[n,n,n],selected=I,killed=O,breaks_exchangeability=non,
        rows=[[(k,str(q)) for k,q in sorted(p.items())] for p in F0]);print('non-invariant generators',non,'rows supports',list(map(len,F0)),flush=True)
    (HERE/f'E35-odd-X-completion-n{n}-coordinates.json').write_text(json.dumps(S,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
