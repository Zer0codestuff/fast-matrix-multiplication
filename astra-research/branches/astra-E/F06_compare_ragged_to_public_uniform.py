"""Close known homogeneous serendipitous grouping before comparing uneven groups."""
from pathlib import Path
from copy import deepcopy
from collections import defaultdict,Counter
import json,time,sys
from E45_adaptive_outer_scan import D
p=Path(__file__).parent
def run(N):
    tm=time.perf_counter();Qn=96;A={}
    V={K:int(r)for r,K in zip((p/'E48-rank-table-expanded_astra-adaptive-cap96.txt').read_text().split(),((a,b,c)for a in range(1,Qn+1)for b in range(a,Qn+1)for c in range(b,Qn+1)),strict=True)}
    for nm in ['E48-gauged-outer-expanded_astra-cap96.json','E49-strassen-unbalanced-expanded_astra-d10-cap96.json','E50-all-unbalanced-outer-expanded_astra-d5-cap96.json']:
       for W in json.load(open(p/nm))['winners']:
          h,r=(tuple(W['shape']),W['gauged'])if isinstance(W,dict)else(tuple(W[:3]),W[4]);V[h]=min(V[h],r)
    for d in range(5,48):
       R=(8*d**3+54*d*d+76*d+9)//3
       for k in range(1,d-3):
          q=(2*d-k,2*d+1,2*d+1);r=R-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
          V[q]=min(V[q],r)
    f=p/'F05-BROAD-UNGROUPED-TABLE-cap96.txt'
    label='-plus-F05' if f.exists() else ''
    if f.exists():
       for h,r in zip(V,map(int,f.read_text().split()),strict=True):V[h]=min(V[h],r)
    D.N=N;D.A.tables={}
    for h,r in V.items():
       if h[-1]<=N:D.A.put('closed prior techniques',h,r)
    G=json.load(open(p/'F03-OUTER-COMMON-GROUPING-cap96-mode0.json'))
    G0={}
    for W in G['wins']:
       h=tuple(sorted(W['dims']));r=W['rank']
       if h[-1]<=N:
          D.A.put('existing builder homogeneous groups',h,r);G0[h]=min(G0.get(h,r),r)
    # It matters that padding/concat also propagate the homogeneous gains first.
    A=D.run();print('homogeneous+plain closure',len(A),time.perf_counter()-tm,flush=True)
    F=json.load(open(p/f'F03-OUTER-COMMON-GROUPING-cap{N}-mode1.json'))
    W={}
    for q in F['wins']:
       h=tuple(sorted(q['dims']));r=q['rank']
       if r>=A[h] or (h in W and W[h]['rank']<=r):continue
       W[h]={**q,'prior_homogeneous_closure':A[h],'delta':A[h]-r}
    for h,z in W.items():D.A.put('uneven clipped grouping',h,z['rank'])
    C=D.run()
    T=dict(n=N,homogeneous=len(G0),homogeneous_closure_improves=sum(A[h]<V[h]for h in A),ragged_direct=len(W),ragged_postclosure=sum(C[h]<A[h]for h in A),
           largest=sorted(W.values(),key=lambda z:-z['delta']),time=time.perf_counter()-tm)
    print({k:v if k!='largest'else v[:4] for k,v in T.items()},flush=True)
    (p/f'F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap{N}{label}.json').write_text(json.dumps(T,indent=2)+'\n')
    (p/f'F06-HOMOGENEOUS-CLOSED-TABLE-cap{N}{label}.txt').write_text(' '.join(str(A[a,b,c])for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
