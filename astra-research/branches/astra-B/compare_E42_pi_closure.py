"""Compare uniform Pi improvement against a local closure with all E40/E41 seeds."""
from pathlib import Path
from math import comb,log
import sys,json,time
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'astra-D'))
import audit_E35_closure_independent as D
D.N=int(sys.argv[1]) if len(sys.argv)>1 else 128
E43='--two-leg' in sys.argv
name='E43-TWO-PI' if E43 else 'E42-PI'
candidate=name+'-candidate'
start=time.perf_counter();D.seed_tables(True)
for d in range(4,(D.N+3)//2+1):
 m=2*d
 D.A.put('E35-strong',(m,m+1,m+1),D.ro(d)-2*d*(d+1)-4*d-1)
 base=D.ro(d)-4*d*(d+1)-6*d-2
 D.A.put('E35-strong',(m,m,m+1),base)
 for k in range(1,d-3):
  A=base-k*(6*d+4)-4*comb(k,2)-2*comb(k,3)
  D.A.put('B-E38-clean',(m-k,m,m+1),A)
  if E43:D.A.put(candidate,(m-k,m,m+1),A-k*(d-k-1))
  for l in range(1,k+1):
   R=A-l*(6*d+1-2*k)-l*(l-1)-2*comb(l,3)
   D.A.put('E40-E41-clean',(m-k,m-l,m+1),R)
   if E43:
    D.A.put('E42-PI-verified',(m-k,m-l,m+1),R-l*(d-k-1))
    D.A.put(candidate,(m-k,m-l,m+1),R-(l+k)*(d-k-1))
   else:D.A.put(candidate,(m-k,m-l,m+1),R-l*(d-k-1))
C=D.A.tables.pop(candidate);A=D.run();print('preceding completed',len(A),time.perf_counter()-start,flush=True)
D.A.tables[candidate]=C;B=D.run();Z=[]
for h,v in A.items():
 w=B[h];assert v>=w
 if v>w:Z.append(dict(shape=h,prior=v,after=w,savings=v-w,seed=h in C and w==C[h]))
Z.sort(key=lambda t:(-t['savings'],t['shape']))
exp=lambda T:min((3*log(r)/log(a*b*c),(a,b,c),r)for (a,b,c),r in T.items() if a>1)
out=dict(cap=D.N,scope='pinned D expanded plus strong E35, clean B E38 and clean E40/E41'+(', E42, versus E43 only' if E43 else ', versus E42 only')+'; not a literature-global envelope',sources=sorted(x for x in D.A.tables if 'permissive' not in x),improved=len(Z),sum_savings=sum(x['savings'] for x in Z),exponents=[exp(A),exp(B)],direct=sum(x['seed'] for x in Z),top=Z[:20],all=Z,elapsed=time.perf_counter()-start)
(p/f'{name}-CLOSURE-{D.N}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k not in ('all','top')},Z[:5],flush=True)
