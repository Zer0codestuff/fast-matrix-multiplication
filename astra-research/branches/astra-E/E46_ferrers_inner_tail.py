"""Refine each E45 inner leaf using its actual three biclique support tails."""
from pathlib import Path
from itertools import product
from functools import lru_cache as memo
from collections import Counter
import json,sys,time
from E45_adaptive_outer_scan import D,base,p
from verify_E33_rank48_seed_and_color_fusion import parse
from compose_E20_exact_rectangular import pack,permute
def run(N):
 t0=time.perf_counter();J=json.load(open(p/f'E45-adaptive-outer-cap{N}.json'));W=J['all'];base(N);A=D.run();sources={q['file']:q for q in json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes'] if q.get('file')}
 print('base',len(A),len(W),time.perf_counter()-t0,flush=True)
 @memo(None)
 def raw(file,pi,shape):
    R=sources[file];X=[]
    for rec in R['multiplications']:
       _,e=rec.split('=',1);aa,bb=e.split(')*(');X.append([parse(aa.strip()[1:],'a'),parse(bb.strip()[:-1],'b'),{}])
    for s in R['elements']:
       n,f=s.split('=',1);i,j=map(int,n.strip()[1:]);Z=parse(f,'m')
       for u,v in Z.items():X[int(u[1:])-1][2]['c'+str(j)+str(i)]=v
    Y=[(1,tuple({(int(k[-2])-1)*shape[(j+1)%3]+int(k[-1])-1:v for k,v in W.items()} for j,W in enumerate(U))) for U in X]
    Q,O=permute(pack(shape,Y),pi)
    return [[tuple((i//Q[(k+1)%3],i%Q[(k+1)%3]) for i,c in t) for k,t in enumerate(S)] for w,S in O]
 levels=list(product((0,1),repeat=3))
 boxes=[]
 for X in product((1,2,3),repeat=3):
    M=sum(1<<j for j,T in enumerate(levels) if all(x&(1<<a) for x,a in zip(X,T)))
    boxes.append((M,X))
 bybit=[[pair for pair in boxes if pair[0]&(1<<j)] for j in range(8)]
 @memo(None)
 def cover(q,mask):
    if not mask:return (0,())
    j=(mask&-mask).bit_length()-1;best=None
    for M,X in bybit[j]:
        if M&mask!=M:continue
        L=tuple(sorted(q[i]*int(bool(t&1))+int(bool(t&2)) for i,t in enumerate(X)));r=A[L]
        b,B=cover(q,mask^M);payload=(r+b,(X,*B))
        if best is None or payload<best:best=payload
    return best
 @memo(None)
 def masks(file,pi,shape,pat):
    R=raw(file,pi,shape);out=[]
    for S in R:
        U0=[]
        for i,Q in enumerate(S):
            j=(i+1)%3;a,b=pat[i],pat[j];G=set()
            for u,v in Q:
                for x,y in product(range(1+a[u]),range(1+b[v])):G.add((x,y))
            U0.append(G)
        mask=sum(1<<j for j,(a,b,c) in enumerate(levels) if (a,b) in U0[0] and (b,c) in U0[1] and (c,a) in U0[2])
        out.append(mask)
    return tuple(out)
 winners=[];holes=0
 for R in W:
    Q=tuple(min(t) for t in R['partitions']);pat=tuple(tuple(a-q for a in b) for b,q in zip(R['partitions'],Q))
    m=R['outer'];M=masks(m['file'],tuple(R['outer_permutation']),tuple(m['shape']),pat)
    cost=0;rows=[]
    for U in M:
        r,L=cover(Q,U)
        h=tuple(sorted(Q[j]+max(x[j] for i,x in enumerate(levels) if U&(1<<i)) for j in range(3)));m0=A[h]
        if m0<r:r,L=m0,()

        cost+=r
        if r<m0:holes+=1
        rows.append(dict(mask=U,old_rectangle=h,old_rank=m0,new_rank=r,partition=L))
    assert cost<=R['adaptive']
    if cost<R['adaptive']:winners.append(dict(**R,masked=cost,delta=R['adaptive']-cost,rows=rows))
 winners.sort(key=lambda t:(-t['delta'],t['shape']))
 for R in W:D.A.put('E45-first-adaptive-stage',R['shape'],R['adaptive'])
 B=D.run()
 for R in winners:D.A.put('E46-Ferrers-masked-adaptive',R['shape'],R['masked'])
 C=D.run() if winners else B
 U=[dict(shape=h,prior=b,after=C[h],delta=b-C[h]) for h,b in B.items() if C[h]<b]
 U.sort(key=lambda t:(-t['delta'],t['shape']))
 obj=dict(cap=N,checked_outer_recipes=len(W),winners=len(winners),sum_strict_inner_gains=holes,additional_closed=len(U),largest=winners[:20],best_propagated=U[:20],all=winners,all_propagated=U,secs=time.perf_counter()-t0)
 (p/f'E46-ferrers-inner-tail-cap{N}.json').write_text(json.dumps(obj,indent=2)+'\n')
 print({k:v for k,v in obj.items() if k not in ('largest','best_propagated','all','all_propagated')},flush=True);print('top',[(t['shape'],t['adaptive'],t['masked']) for t in winners[:8]],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
