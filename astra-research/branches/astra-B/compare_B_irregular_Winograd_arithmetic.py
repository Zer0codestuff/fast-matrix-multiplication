"""Matched row-irregular 7-product wrapper comparison with the same leaf arithmetic on both sides."""
from pathlib import Path
from dataclasses import replace,asdict
from itertools import product
from math import prod
import sys,json,time,gzip
from compare_E35_arithmetic_closure import A,auditable,multiply
from compare_B_odd_arithmetic_matched import offered,e51_seeds
from compare_B_E51_coupled_arithmetic import witness_seeds
HERE=Path(__file__).resolve().parent

def run(cap,blocks):
    t0=time.monotonic();R=[replace(s,augmented=0)for s in A.seeds(cap,True)+auditable(cap,False)+auditable(cap,True)+offered(cap)+e51_seeds(cap)+witness_seeds(cap)]
    raw=R+multiply(R,cap);common={u.tag:u for u in raw+list(A.inflate(raw,cap,True))};D={};T=[]
    for n in range(10,cap//2+1):
        for u in range(max(2,n-6),min(cap,n+10)+1):
            for v in range(max(2,u-5),u+1):
                if u+v>cap:continue
                T.append((u,v,n))
    Q=sorted({tuple(sorted((u,n,n)))for u,v,n in T}|{tuple(sorted((v,n,n)))for u,v,n in T})
    doc=dict(cap=cap,shape_launches=len(T),leaf_shapes=len(Q),scope='Matching normalized scalar arithmetic DP with identical input seeds and identical per-block arithmetic-optimized leaves. For each irregular row split, reference adds direct Strassen and contender adds Winograd with same 4×big+3×small leaves. Per-cell output corrections are exact. No performance/timing claim.',blocks={})
    for b in blocks:
        guard=A.run(max(max(q) for q in Q),b,{k:v for k,v in common.items()if max(v.shape)<=max(max(q) for q in Q)},Q)
        def where(w):return w['shape']
        L={tuple(x['shape']):x for x in guard['details']};assert L.keys()==set(Q)
        pool=dict(common);cases={}
        for u,v,n in T:
            big=L[tuple(sorted((u,n,n)))];small=L[tuple(sorted((v,n,n)))]
            S=(u+v,2*n,2*n);r=4*big['rank']+3*small['rank']
            normalized_inner=4*(big['linear']+prod((big['shape'][0],big['shape'][2]))-u*n)+3*(small['linear']+prod((small['shape'][0],small['shape'][2]))-v*n)
            # The leaf output dimensions here are the actual block u×n/v×n,
            # even if its own matching DP was invoked on a sorted permutation.
            mc=normalized_inner+S[0]*S[2]
            w0=4*n*n+(4*u+7*v)*n;s0=5*n*n+(4*u+9*v)*n
            assert s0-w0==n*n+2*v*n
            for tag,count,aug in [('plain',s0,0),('shared',w0,1)]:
                name=f'row2-{tag}-{u}-{v}-{n}';Q0=A.Seed(tuple(sorted(S)),r,mc+count,aug,name,'B-E51-IRREGULAR-WINOGRAD-OUTER-COST.md',S,None)
                pool[name]=Q0;cases[name]=dict(u=u,v=v,n=n,mode=tag,output=S,rank=r,linear=mc+count-S[0]*S[2],outer_linear=count,leaves=[tuple(big['shape']),tuple(small['shape'])])
        targets=[(51,62,62),(52,62,62),(58,62,62),(57,60,60),(53,62,62),(cap,cap,cap)];targets=[s for s in targets if max(s)<=cap]
        out=A.run(cap,b,pool,targets)
        top=[tuple(x['shape'])for x in out['top'][:10] if tuple(x['shape']) not in targets]
        if top:out=A.run(cap,b,pool,targets+top)
        used=set()
        def reccase(t):
            if t['op']=='SPLIT':reccase(t['first']);reccase(t['second'])
            elif t['op']=='SEED' and t['tag']in cases:used.add(t['tag'])
        for q in out['details']:reccase(q['witness'])
        used_leaves={tuple(s)for tag in used for s in cases[tag]['leaves']}
        doc['blocks'][b]=dict(result=out,used_outer={tag:cases[tag]for tag in sorted(used)},replayed_inner=[L[q] for q in sorted(used_leaves)])
        print(b,out['improved'],out['volume'],out['total_normalized_saving'],out['top'][:3],flush=True)
    doc['elapsed']=time.monotonic()-t0
    (HERE/f'B-E51-IRREGULAR-WINOGRAD-MATCHED-COMPARISON-cap{cap}-b{"-".join(map(str,blocks))}.json.gz').write_bytes(gzip.compress(json.dumps(doc,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
