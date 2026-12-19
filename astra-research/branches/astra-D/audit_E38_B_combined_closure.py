"""Conservative project-cap comparison, assembled independently in branch D."""
from math import comb,log
from pathlib import Path
import audit_E35_closure_independent as D
import json,time,sys
extra='--plus-edge' in sys.argv
t=time.perf_counter(); D.N=128
D.seed_tables(True)
for d in range(4,66):
 m=2*d
 D.A.put('E35-strong',(m,m+1,m+1),D.ro(d)-2*d*(d+1)-4*d-1)
 D.A.put('E35-strong',(m,m,m+1),D.ro(d)-4*d*(d+1)-6*d-2)
 if d>=5:D.A.put('E37-direct',(m-1,m,m+1),D.ro(d)-4*d*(d+1)-11*d-6)
D.A.put('E37-exact-d16',(31,32,33),14654);D.A.put('E37-exact-d23',(45,46,47),40065)
base={}; cc={}; box=[]
for d in range(5,65):
 m=2*d
 for k in range(1,d-3):
    R=D.ro(d)-4*d*(d+1)-6*d-2-k*(5*d+4)-4*comb(k,2)
    if m+1>D.N:continue
    h=m-k,m,m+1
    V=R-2*comb(k,3);W=R-k*(d-1);X=V-k*(d-1)
    if extra:W-=k-1;X-=k-1
    D.A.put('E38-cubic',h,V)
    D.A.put('B-multirow-without-E-cubic',h,W)
    base[h]=d,k,V,W,X
D.A.put('E38-exact-d16-k3-all-pair-orbits',(29,32,33),14456)
before=D.run();print('preceding completed',len(before),'seconds',time.perf_counter()-t,flush=True)
for h,(d,k,V,W,X) in base.items():D.A.put('B-E-combined',h,X)
after=D.run();print('combined completed',len(after),'seconds',time.perf_counter()-t,flush=True)
def stats(I):return min((3*log(r)/log(a*b*c),(a,b,c),r)for (a,b,c),r in I.items() if a>1)
F=[];G=[];M=[]
for h,v in sorted(before.items()):
 w=after[h];assert v>=w
 if w!=v:F.append(dict(shape=h,prior=v,after=w,savings=v-w,is_direct=h in base and w==base[h][-1]))
for h,(d,k,V,W,X) in base.items():
 y=dict(shape=h,d=d,k=k,prior=before[h],after=after[h],family_bound=X,direct_savings=max(0,before[h]-X))
 if k==d-4:M.append(y)
 if y['direct_savings']:G.append(y)
key=lambda v:(-v.get('savings',v.get('direct_savings',0)),v['shape'])
F.sort(key=key);G.sort(key=key)
P={str(h):dict(prior=before[h],after=after[h],candidate=base[h][-1] if h in base else None) for h in [(17,20,21),(29,32,33),(26,32,33),(43,46,47),(53,58,59),(33,58,59),(67,126,127),(44,80,81)]}
out=dict(cap=128,sources=sorted(x for x in D.A.tables if 'permissive' not in x),improved=len(F),direct=len(G),strongest_direct=G[:30],largest_k=M,points=P,top=F[:30],exponents=[stats(before),stats(after)],all=F)
Path('audit_E38_B_combined_closure_result'+('_plus_edge' if extra else '')+'.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k not in ('all','largest_k','top','strongest_direct')},G[:4],flush=True)
