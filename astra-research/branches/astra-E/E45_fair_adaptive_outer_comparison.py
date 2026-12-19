"""Use exactly the same verified outer palettes and operations on nested seed universes."""
from pathlib import Path
from copy import deepcopy
from math import log,prod
import sys,json,time,subprocess
from E45_adaptive_outer_scan import D,outer,base,p
def run(N):
 t0=time.perf_counter();O,M=outer();D.N=N
 initial=deepcopy(D.A.tables)
 targets=[(93,93,93),(89,89,89),(65,65,65),(89,89,95),(67,91,91),(57,57,59),(31,31,33),(68,68,69)]
 stages={};opt={}
 for name in ('public','prior_project','prior_project_plus_full_odd','expanded_astra'):
    D.A.tables=deepcopy(initial)
    if name=='public':D.A.tables={k:D0 for k,D0 in initial.items() if not k.startswith('user-')}
    if name=='prior_project_plus_full_odd':
        for n in range(9,N+4,2):D.A.put('Conservative-full-odd-source',(n,n,n),D.ro((n-1)//2))
    if name=='expanded_astra':base(N)
    A=D.run()
    lines=[f'{N} {len(O)}',' '.join(str(A[a,b,c]) for a in range(1,N+1) for b in range(a,N+1) for c in range(b,N+1))]
    for Q,L,i,pi in O:
        lines.append(' '.join(map(str,(*Q,len(L),i))));lines.extend(' '.join(str(t) for a in q for t in a) for q in L)
    r=subprocess.run([str(p/'E45_adaptive_outer.run')],input='\n'.join(lines)+'\n',text=True,stdout=subprocess.PIPE,check=True)
    W=json.loads(r.stdout)
    for a,b,c,b0,n,j,A0,B0,C0,*K in W:D.A.put('identical-one-pass-adaptive', (a,b,c),n)
    B=D.run() if W else A
    opt[name]=B
    exp=lambda C:min((3*log(r)/log(prod(h)),h,r) for h,r in C.items() if h[0]>1)
    D0=dict(direct=len(W),any_after=sum(B[h]<r for h,r in A.items()),exponents=[exp(A),exp(B)],targets=[[h,A[h],B[h]] for h in targets if h in A])
    stages[name]=D0;print(name,D0,'secs',round(time.perf_counter()-t0,1),flush=True)
 comp={};B=opt['expanded_astra']
 for name in ('public','prior_project','prior_project_plus_full_odd'):
    A=opt[name];assert all(B[h]<=r for h,r in A.items());W=sorted(((r-B[h],h,r,B[h]) for h,r in A.items() if B[h]<r),reverse=True)
    comp[name]=dict(additional_improved_by_expanded_seed_palette=len(W),largest=W[:20]);print(name,comp[name]['additional_improved_by_expanded_seed_palette'],W[:3],flush=True)
 out=dict(cap=N,verified_outer_sources=len(M),outer_patterns=len(O),rule='same balanced adaptive one-pass, then same nonadaptive closure on added seeds',stages=stages,comparing_expanded_with=comp,elapsed=time.perf_counter()-t0)
 (p/f'E45-fair-adaptive-outer-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
