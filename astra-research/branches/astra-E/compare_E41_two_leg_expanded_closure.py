from pathlib import Path
from math import log
import sys,json,time
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'astra-D'))
import audit_E35_closure_independent as D
D.N=int(sys.argv[1]);start=time.perf_counter();D.seed_tables(True)
for d in range(4,(D.N+3)//2+1):
  m=2*d
  D.A.put('E35-strong',(m,m+1,m+1),D.ro(d)-2*d*(d+1)-4*d-1)
  D.A.put('E35-strong',(m,m,m+1),D.ro(d)-4*d*(d+1)-6*d-2)
  for k in range(1,d-3):
    R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)
    D.A.put('B+D-E38-combined',(m-k,m,m+1),R)
for d in range(5,(D.N+3)//2+1):
  m=2*d
  for k in range(1,d-3):
    for l in range(1,k+1):
      R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)-l*(5*d-2*k)-l*(l-1)
      if R>(m-k)*(m-l)*(m+1):continue

      D.A.put('E39-double-AB',(m-k,m-l,m+1),R)
for d in range(5,(D.N+3)//2+1):
  m=2*d
  for k in range(1,d-3):
    for l in range(1,k+1):
      R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)-l*(6*d+1-2*k)-l*(l-1)
      if R>(m-k)*(m-l)*(m+1):continue

      D.A.put('E40-complete-AB',(m-k,m-l,m+1),R)
A=D.run();print('preceding completed',len(A),time.perf_counter()-start,flush=True)
for d in range(5,(D.N+3)//2+1):
  m=2*d
  for k in range(1,d-3):
    for l in range(1,k+1):
      R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)-l*(6*d+1-2*k)-l*(l-1)-l*(l-1)*(l-2)//3
      if (m-k,m-l,m+1) not in A or R>=A[m-k,m-l,m+1]:continue

      D.A.put('E41-two-leg-cubic',(m-k,m-l,m+1),R)
B=D.run();Z=[]
for h,v in A.items():
 w=B[h];assert v>=w
 if w<v:Z.append(dict(shape=h,prior=v,after=w,savings=v-w,seed=h in D.A.tables['E41-two-leg-cubic'] and w==D.A.tables['E41-two-leg-cubic'][h]))
Z.sort(key=lambda t:(-t['savings'],t['shape']))
exp=lambda T:min((3*log(r)/log(a*b*c),(a,b,c),r)for (a,b,c),r in T.items() if a>1)
out=dict(cap=D.N,sources=sorted(x for x in D.A.tables if 'permissive' not in x),improved=len(Z),exponents=[exp(A),exp(B)],direct=sum(x['seed'] for x in Z),top=Z[:20],all=Z,elapsed=time.perf_counter()-start)
(p/f'E41-two-leg-cubic-expanded-closure-cap{D.N}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k not in ('all','top')},Z[:5],flush=True);print('direct examples', [x for x in Z if x['seed']][:16],flush=True)
