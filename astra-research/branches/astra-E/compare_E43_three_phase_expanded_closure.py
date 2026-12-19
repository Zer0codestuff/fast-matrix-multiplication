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
for d in range(5,(D.N+3)//2+1):
  m=2*d
  for k in range(1,d-3):
    for l in range(1,k+1):
      R=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)-l*(6*d+1-2*k)-l*(l-1)-l*(l-1)*(l-2)//3
      if R>(m-k)*(m-l)*(m+1):continue

      D.A.put('E41-two-leg-cubic',(m-k,m-l,m+1),R)
A=D.run();print('preceding completed',len(A),time.perf_counter()-start,flush=True)
candidates=0;tested=0;skips=0;exact_winners=[]
for d in range(5,(D.N+3)//2+1):
  m=2*d
  for k in range(1,d-3):
    K0=D.ro(d)-4*d*(d+1)-6*d-2-k*(6*d+3)-2*k*(k-1)-k*(k-1)*(k-2)//3-(k-1)
    for l in range(1,k+1):
      B1=K0-l*(6*d+1-2*k)-l*(l-1)-l*(l-1)*(l-2)//3
      for u in range(1,l+1):
        H=tuple(sorted((m-k,m-l,m+1-u)))
        if H not in A:continue
        tested+=1
        R=B1-u*(5*d-2*k-l)-1-u*(u-1)*(u-2)//3
        if R>=A[H]:continue
        candidates+=1;exact_winners.append((A[H]-R,H,(d,k,l,u),R));D.A.put('E43-triple-axis-cubic',H,R)
out=dict(cap=D.N,tested=tested,direct_seed_candidates=candidates,top=sorted(exact_winners,reverse=True)[:30],elapsed=time.perf_counter()-start)
print(out,flush=True)
(p/f'E43-triple-axis-expanded-closure-cap{D.N}.json').write_text(json.dumps(out,indent=2)+'\n')
