"""Conservative incremental comparison using same E45+E48+E49 recipes."""
from pathlib import Path
from copy import deepcopy
from math import log,prod
import sys,json,time
from E45_adaptive_outer_scan import D,base,p
def run(N):
 t0=time.perf_counter();D.N=N;base(N)
 keys=[(a,b,c)for a in range(1,N+1)for b in range(a,N+1)for c in range(b,N+1)]
 A={h:int(r)for h,r in zip(keys,(p/f'E48-rank-table-expanded_astra-adaptive-cap{N}.txt').read_text().split(),strict=True)}
 E48=json.load(open(p/f'E48-gauged-outer-expanded_astra-cap{N}.json'))['winners']
 Z={tuple(x['shape']):x['gauged']for x in E48}
 for a,a1,a2,x,y,*_ in json.load(open(p/f'E49-strassen-unbalanced-expanded_astra-d10-cap{N}.json'))['winners']:
    h=(a,a1,a2);Z[h]=min(Z.get(h,x),y)
 for h,r in [*A.items(),*Z.items()]:D.A.put('E45-E48-E49-known-bound',h,r)
 A=D.run();print('base closed',round(time.perf_counter()-t0,1),flush=True)
 M=[]
 for d in range(5,(N-1)//2+1):
    for k in range(1,d-3):
        q=(2*d-k,2*d+1,2*d+1);r=D.ro(d)-2*d*d-6*d-k*(8*d+k)-k*(k-1)*(k-2)//3
        if r<A[q]:M.append((A[q]-r,q,A[q],r))
        D.A.put('E51-uniform-complete-1-defect',q,r)
 B=D.run();S=sorted(((r-B[h],h,r,B[h])for h,r in A.items()if B[h]<r),reverse=True)
 exp=lambda C:min((3*log(r)/log(prod(h)),h,r)for h,r in C.items()if h[0]>1)
 out=dict(cap=N,baseline='scoped E45 fixed point then E48 and E49 one-pass plus ordinary closure',exact_direct_improvements=len(M),direct=sorted(M,reverse=True),new_total_closure=len(S),largest=S[:35],exponents=[exp(A),exp(B)],seconds=time.perf_counter()-t0)
 (p/f'E51-comparison-strong-adaptive-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k not in ('direct','largest')else v[:8]for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
