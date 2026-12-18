"""Enumerate colour/vertex index alignments inside the exact outer 4x4/48 palette."""
from functools import lru_cache as memo
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import product, permutations, combinations
from pathlib import Path
import json,sys
from slp_tools import parse,transpose,calc
from specialize_E33_fused_trace import stage
from evaluate_mod_fmm import live

def partitions(layout):
    if layout=='colour-outer':
        V=[tuple(int(i in a) for i in range(4)) for a in combinations(range(4),2)]
        return product([v for v in V if v[0]==0],V,V),8
    V=list(permutations(range(4)))
    return product([tuple(range(4))],V,V),4

def group(S):
    nil=(F(0),)*16
    def norm(a):
        s=next((x for x in a if x),F(0))
        return (s,tuple(q/s for q in a)) if s else (0,nil)
    L=[]
    for U in S:
        w=F(1);V=[]
        for a in U:
            q,b=norm(a);w*=q;V.append(b)
        if w:L.append((w,V))
    rank0=len(L);table=[]
    for run in range(5):
        old=len(L)
        for k in (0,1,2):
            a,b=(k+1)%3,(k+2)%3;G={}
            for w,V in L:
                key=V[a],V[b]
                z=G.get(key,nil);G[key]=tuple(i+w*j for i,j in zip(z,V[k]))
            L=[]
            for (A,B),u in G.items():
                w,z=norm(u)
                if w:
                    v=[None]*3;v[k]=z;v[a]=A;v[b]=B;L.append((w,v))
        if old==len(L):break
        table.append(old-len(L))
    return len(L),rank0,table

def run(layout,m=96):
    p=Path(f'E33-FUSED-TRACE-SPECIALIZED-m{m}-{layout}.json');D=json.loads(p.read_text())
    S0=parse('sources/201_L.slp',16,48);S1=parse('sources/201_R.slp',16,48);S2=transpose(parse('sources/201_P.slp',48,16))
    P=(S0,S1,S2);V=[calc(z)[1] for z in P]
    stages,nz=partitions(layout)
    marks={int(k):v['inner_terms'] for k,v in D['mask_patterns'].items()}
    unit=(True,)*16
    @memo(None)
    def score(bits):
        S=[V[p] if k==unit else [tuple(x if ok else F(0) for x,ok in zip(a,k)) for a in V[p]]
           for p,k in enumerate(bits)]
        ok=[i for i in range(48) if all(any(a[i]) for a in S)]
        M=[[a[i] for a in S] for i in ok]
        r,raw,h=group(M) if bits!=(unit,unit,unit) else (48,48,[])
        assert raw==len(ok)
        A,O=zip(*(stage(z,k) for z,k in zip(P,bits)))
        counts=[sum(live(t,[o[i] for i in ok])[1].values()) for t,o in zip(A,O)]
        # Each pair merge keeps two live factors and can add a scaled
        # summand to the third. Charge ≤2 linears per rank drop, including
        # exact cancellation; no optimism about extra CSE is used.
        b=sum(counts)+2*(raw-r)
        return r,b,dict(rank=r,raw=raw,group_steps=h,direct_before_group=counts,direct_upper=b)
    data=[]
    for G in stages:
        # The standard output SLP is row-major (A row, B column), so the
        # direct third trace factor uses axis 0 first here, then 2.
        masks=tuple(tuple(a!=b for a,b in product(G[p],G[q])) for p,q in ((0,1),(1,2),(0,2)))
        assert all(sum(x)==16-nz for x in masks)
        rank=0;direct=sum((16-nz)*a+nz*b for a,b in D['inner_stage_full_and_zero_diagonal_by_leg'])
        S={}
        for q,n in marks.items():
            mk=tuple(masks[p] if q>>p&1 else unit for p in range(3));r,b,h=score(mk)
            rank+=r*n;direct+=b*n;S[q]=h
        rank+=D['rebate_products'];direct+=sum(D['rebate_direct'])
        C=rank+direct-4*m*(m-1)
        data.append((rank,C,G,S))
    pretty=lambda q:dict(rank=q[0],linear=q[1],axis_outer_group=q[2],pattern=q[3],scalar=q[0]+q[1])
    rank0=min(data,key=lambda q:q[:2]);arith=min(data,key=lambda q:(q[0]+q[1],q[0]))
    Q=dict(layout=layout,bulk_m=m,enumerated=len(data),cached_patterns=score.cache_info().currsize,
           mask_populations=marks,rank_maximal=pretty(rank0),scalar_minimal=pretty(arith),
           scope='Exact restricted outer rank48 factors plus exact pair coalescing; arithmetic charge 2 per coalesced term.')
    Path(f'E33-COLOUR-PALETTE-OPT-m{m}-{layout}.json').write_text(json.dumps(Q,indent=2)+'\n')
    print(Q,flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'colour-outer')
