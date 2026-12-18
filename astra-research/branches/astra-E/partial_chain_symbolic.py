"""Prove parametric upper bounds along a finite chain of invariant partial cuts."""
from collections import Counter
from math import prod
import json,sys
from sympy import Poly,QQ,symbols
from five_cut_symbolic import K,m,zero,one,vs,co,decode,init,cuts,row_options
from six_cut_partial_symbolic import PartialCut,ix
from six_cut_symbolic import as_tuple,HERE


def terminal_coords(tag,j,delmap):
    z=(j+1)%3;a=vs(*tag[1]);p=max(a,default=5)+1
    f0=[q for q in row_options(j,5) if q not in delmap[j]];f1=[q for q in row_options(z,5) if q not in delmap[z]]
    for u in f0+[(k,i) for k in range(2) for i in (*a,p)]:
        for v in f1+[(k,i) for k in range(2) for i in (*a,p)]+([(0,p+1),(1,p+1)] if u[1]==p else []):yield u,v


def step(C,d,stage,delmap,killed):
    ax,_,mode=C['cut'];coord=ix(C['original'],d);G=PartialCut(C,d,stage);cuts.append(G);delmap[ax].add(coord)
    f=symbols('m');denoms={Poly(x.denom.as_expr(),f,domain=QQ).monic() for M in (*G.blocks,G.UI,G.DI) for row in M for x in row}
    poles={r for p in denoms for r in p.ground_roots() if r.q==1 and r>=7}
    H=Counter();N=0;direct=Counter();x=(ax-1)%3 if mode=='row' else ax
    for tag,j,cnt in C['death_seed']:
        t=decode(as_tuple(tag));assert t not in killed;killed.add(t);b=len(vs(*t[1]));u0=3 if b==3 and t[0]=='triangle_cube' else 1
        assert cnt*u0==prod(d-6-k for k in range(b)),(tag,cnt)
        for u,v in terminal_coords(t,j,delmap):assert not co(stage,j,t,u,v),(tag,j,u,v);N+=1
        H[b]+=K(1)/u0
        if j==x:direct[b]+=K(1)/u0
    out=dict(axis=ax,coord=coord,mode=mode,verified_deaths={k:str(v) for k,v in sorted(H.items())},coefficients=N,
             direct_deaths={k:str(v) for k,v in sorted(direct.items())},
             poles=sorted(map(str,poles)),matrix_denominators=sorted(str(p.as_expr()) for p in denoms))
    print(stage,json.dumps(out),flush=True)
    return out, H


def run(path,j):
    F=json.load(open(path));d=F['d'];C=F['prior']+[F['results'][j]];init(5)
    delmap=[set() for _ in range(3)];S=Counter({0:K(245),1:K(39)});out=[]
    killed={decode(as_tuple(t)) for A in json.load(open(HERE/'five-cut-death-seed.json'))['stages'] for t,_,_ in A}
    for s,R in enumerate(C,start=6):
        rec,H=step(R,d,s,delmap,killed);S.update(H);out.append(rec)
    N=2*(m+6);no=(N**3+9*N*N+17*N+12)/3
    rank=no-sum((k*prod(m-j for j in range(e)) for e,k in S.items()),zero)
    extra=list(map(len,delmap));s0=[5,0,0];A=dict(domain='integer d>=13 (m=d−6) except listed poles',shape=[f'2d-{a+b}' for a,b in zip(s0,extra)],bound=str(rank),
              symbolic_total_deaths={k:str(v) for k,v in sorted(S.items())},
              steps=out, source_scout=path, choice=j)
    suffix='' if '-from0-' in path else '-'+path.rsplit('/',1)[-1].removesuffix('.json')
    name=HERE/f'partial-chain-{len(C)+5}-choice{j}{suffix}-certificate.json';name.write_text(json.dumps(A,indent=2));print(json.dumps(A,indent=2),flush=True)

if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]) if len(sys.argv)>2 else 0)
