from pathlib import Path
from math import log
import sys,json,time
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'astra-D'))
import audit_E35_closure_independent as D
D.N=int(sys.argv[1]);full='--pairs' in sys.argv;start=time.perf_counter()
D.seed_tables(True)
for d in range(4,(D.N+3)//2+1):
  m=2*d
  D.A.put('E35-strong',(m,m+1,m+1),D.ro(d)-2*d*(d+1)-4*d-1)
  D.A.put('E35-strong',(m,m,m+1),D.ro(d)-4*d*(d+1)-6*d-2)
A=D.run();print('preceding completed',len(A),time.perf_counter()-start,flush=True)
for d in range(5,(D.N+3)//2+1):
  m=2*d;D.A.put('E37-direct',(m-1,m,m+1),D.ro(d)-4*d*(d+1)-11*d-6)
if full:
  for d in range(5,(D.N+3)//2+1):
    m=2*d;D.A.put('E37-pair',(m-1,m,m+1),D.ro(d)-4*d*(d+1)-12*d-4)
else:
  D.A.put('E37-exact-d16',(31,32,33),14655)
B=D.run();Z=[]
for h,v in A.items():
 w=B[h];assert v>=w
 if w<v:Z.append(dict(shape=h,prior=v,after=w,savings=v-w,seed=h in D.A.tables['E37-direct'] and w==D.A.tables['E37-direct'][h]))
Z.sort(key=lambda t:(-t['savings'],t['shape']))
exp=lambda T:min((3*log(r)/log(a*b*c),(a,b,c),r)for (a,b,c),r in T.items() if a>1)
out=dict(cap=D.N,added_full_pair_formula=full,sources=sorted(x for x in D.A.tables if 'permissive' not in x),improved=len(Z),exponents=[exp(A),exp(B)],direct=sum(x['seed'] for x in Z),top=Z[:20],all=Z,elapsed=time.perf_counter()-start)
(p/f'E37-shear-expanded-closure-cap{D.N}{"-pairs" if full else ""}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k not in ('all','top')},Z[:5],flush=True)
