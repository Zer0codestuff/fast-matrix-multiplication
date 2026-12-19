"""Repeat the exact same adaptive stage on conservative and expanded palettes."""
from pathlib import Path
from copy import deepcopy
from math import log,prod
import sys,json,time,subprocess
from E45_adaptive_outer_scan import D,outer,base,p
def run(N):
 t0=time.perf_counter();O,M=outer();D.N=N;initial=deepcopy(D.A.tables)
 targets=[(93,93,93),(89,89,89),(65,65,65),(89,89,95),(67,91,91),(57,57,59),(31,31,33),(68,68,69)]
 stages={};opt={}
 footer=[]
 for Q,L,i,pi in O:
    footer.append(' '.join(map(str,(*Q,len(L),i))));footer.extend(' '.join(str(t) for a in q for t in a) for q in L)
 footer='\n'.join(footer)+'\n'
 for name in ('prior_project_plus_full_odd','expanded_astra'):
    D.A.tables=deepcopy(initial)
    if name.startswith('prior'):
        for n in range(9,N+4,2):D.A.put('Conservative-full-odd-source',(n,n,n),D.ro((n-1)//2))
    if name=='expanded_astra':base(N)
    A=D.run();origin=A;record=[]
    for depth in range(1,10):
        txt=f'{N} {len(O)}\n'+' '.join(str(A[a,b,c]) for a in range(1,N+1) for b in range(a,N+1) for c in range(b,N+1))+'\n'+footer
        r=subprocess.run([str(p/'E45_adaptive_outer.run')],input=txt,text=True,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,check=True)
        W=json.loads(r.stdout)
        for a,b,c,b0,n,j,A0,B0,C0,*K in W:D.A.put('E45-adaptive-round-'+str(depth),(a,b,c),n)
        B=D.run() if W else A
        best=[(r-B[h],h,r,B[h]) for h,r in A.items() if B[h]<r]
        rec=dict(depth=depth,direct=len(W),any_after=len(best),targets=[[h,A[h],B[h]] for h in targets if h in A],largest=sorted(best,reverse=True)[:5]);record.append(rec)
        print(name,rec,'sec',round(time.perf_counter()-t0,1),flush=True);A=B
        if not W:break
    else:raise RuntimeError('adaptive closure not finished in 9 iterations')
    opt[name]=A;exp=lambda C:min((3*log(r)/log(prod(h)),h,r) for h,r in C.items() if h[0]>1)
    stages[name]=dict(rounds=record,unique_total_improvements=sum(A[h]<r for h,r in origin.items()),exponents=[exp(origin),exp(A)],focus=[[h,origin[h],A[h]]for h in targets if h in A])
    (p/f'E45-adaptive-outer-fixedpoint-{name}-cap{N}.json').write_text(json.dumps(stages[name],indent=2)+'\n')
 A=opt['prior_project_plus_full_odd'];B=opt['expanded_astra'];assert all(B[h]<=a for h,a in A.items());W=sorted(((a-B[h],h,a,B[h]) for h,a in A.items() if B[h]<a),reverse=True)
 out=dict(cap=N,verified_outer_sources=len(M),outer_patterns=len(O),stages=stages,extra_shapes=len(W),largest=W[:20],elapsed=time.perf_counter()-t0)
 (p/f'E45-adaptive-outer-fixedpoint-compared-cap{N}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k!='stages'},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
