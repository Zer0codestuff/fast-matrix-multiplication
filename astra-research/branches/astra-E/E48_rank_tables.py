"""Generate frozen closed rank tables for controlled adaptive scans."""
from pathlib import Path
from copy import deepcopy
from math import log,prod
import sys,json,time,subprocess
from E45_adaptive_outer_scan import D,outer,base,p
def run(N):
 t0=time.perf_counter();O,M=outer();D.N=N;initial=deepcopy(D.A.tables)
 footer=[]
 for Q,L,i,pi in O:
    footer.append(' '.join(map(str,(*Q,len(L),i))));footer.extend(' '.join(str(t) for a in q for t in a) for q in L)
 footer='\n'.join(footer)+'\n'
 for name in ('prior_project_plus_full_odd','expanded_astra'):
    D.A.tables=deepcopy(initial)
    if name.startswith('prior'):
        for n in range(9,N+4,2):D.A.put('Conservative-full-odd-source',(n,n,n),D.ro((n-1)//2))
    else:base(N)
    A=D.run()
    flatten=lambda :' '.join(str(A[a,b,c]) for a in range(1,N+1) for b in range(a,N+1) for c in range(b,N+1))+'\n'
    (p/f'E48-rank-table-{name}-base-cap{N}.txt').write_text(flatten())
    for depth in range(1,10):
        txt=f'{N} {len(O)}\n'+flatten()+footer
        r=subprocess.run([str(p/'E45_adaptive_outer.run')],input=txt,text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,check=True)
        W=json.loads(r.stdout)
        for a,b,c,b0,n,j,A0,B0,C0,*K in W:D.A.put('E45-adaptive-round-'+str(depth),(a,b,c),n)
        print(name,depth,len(W),round(time.perf_counter()-t0,1),flush=True)
        if not W:break
        A=D.run()
    else:raise RuntimeError('adaptive closure not finished in 9 iterations')
    (p/f'E48-rank-table-{name}-adaptive-cap{N}.txt').write_text(flatten())
if __name__=='__main__':run(int(sys.argv[1]))
