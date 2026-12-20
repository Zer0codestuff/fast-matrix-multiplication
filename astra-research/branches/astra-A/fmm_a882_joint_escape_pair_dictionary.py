"""Build exact paired-atom union from integer, 2-adic pole, and simultaneous wide seeds."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--limit',type=int,default=45);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));D=[49,63,63]
u,v=[k for k in range(3)if k!=a.axis];n=313
def norm(V):
 h=math.lcm(*(Q(x).denominator for x in V))
 A=tuple(int(Q(x)*h)for x in V);g=math.gcd(*A)
 if not g:return A
 if next(x for x in A if x)<0:g=-g
 return tuple(x//g for x in A)
bank=[N,*[q['path']for q in json.load(open('FMM-A862-even-pivot-rational-seed-exchanges.json'))['seeds']],
       *[q['path']for q in json.load(open('FMM-A881-disjoint-wide-rational-seed-exchange.json'))['seeds']]]
bank=bank[:a.limit]
A=list(zip(*(list(map(tuple,O['uvw'[i]]))for i in [u,v])))
K={ (norm(x),norm(y)):[] for x,y in A}
G=json.load(open(f'FMM-A876-complete-rational-dyad-atlas-free{a.axis}.json'))
for F in G['families']:
 for x,y in itertools.product(F['u_basis'],F['v_basis']):
  P=(norm(x),norm(y))
  if P not in K:A.append(P);K[P]=[]
  K[P].append('fixed_atlas')
for f in bank:
 T=json.load(open(f))
 for x,y in zip(T['uvw'[u]],T['uvw'[v]]):
  P=(norm(x),norm(y))
  if P not in K:A.append(P);K[P]=[]
  K[P].append(f)
print('axis',a.axis,'seeds',len(bank),'unique physical dyads',len(A),flush=True)
B=[]
for x,y in A:
 W0={i*D[v]+j:p*q for i,p in enumerate(x)if p for j,q in enumerate(y)if q}
 B.append(W0)
t0=time.monotonic();done=False
for p0 in (101,103,127):
 if time.monotonic()-t0>=a.seconds:break
 W0={};basis=[];Q0=[None]*len(B);checked=0
 for i,R in enumerate(B):
  if i%50==0 and time.monotonic()-t0>=a.seconds:break
  Y={p:v%p0 for p,v in R.items()if v%p0}
  while Y:
   k=min(Y);x=Y[k]
   if k not in W0:
    t=pow(x,-1,p0);W0[k]={j:y*t%p0 for j,y in Y.items()}
    Q0[i]=len(basis);basis.append(i);break
   V=W0[k]
   for j,v in V.items():
    c=(Y.get(j,0)-x*v)%p0
    if c:Y[j]=c
    elif j in Y:del Y[j]
  checked+=1
 if checked!=len(B):break
 print('p',p0,'basis dimensions',len(basis),'raw native retained',sum(i<n for i in basis),flush=True)
 if basis[:n]!=list(range(n)):continue
 M0=flint.fmpq_mat([[B[j].get(i,0)for j in basis]for i in W0]).inv();rec=[]
 for k,R in enumerate(B):
  if k%50==0 and time.monotonic()-t0>=a.seconds:break
  if Q0[k] is not None:
   rec.append([(Q0[k],1)]);continue
  C=M0*flint.fmpq_mat([[R.get(i,0)]for i in W0])
  V=[(i,Q(str(C[i,0])))for i in range(len(basis))if C[i,0]]
  Y=collections.Counter()
  for i,t in V:
   for j,x in B[basis[i]].items():Y[j]+=t*x
  if {i:v for i,v in Y.items()if v}!=R:
   print('modular independence missed rational rank on atom',k,flush=True);break
  rec.append([(i,str(x))for i,x in V])
 if len(rec)==len(B):done=True;break
if not done:
 print('INCOMPLETE, not emitting coordinate atlas',flush=True);raise SystemExit(2)
P=list(range(len(basis)))
def root(i):
 while P[i]!=i:P[i]=P[P[i]];i=P[i]
 return i
for W in rec:
 for i0,x in W[1:]:P[root(i0)]=root(W[0][0])
C=collections.defaultdict(list);Y=collections.defaultdict(list)
for i0 in range(len(basis)):C[root(i0)].append(i0)
for k,W in enumerate(rec):Y[root(W[0][0])].append(k)
parts=[]
for j0,I in sorted(C.items(),key=lambda x:-len(x[1])):
 H=[i0 for i0 in I if i0<n]
 d=flint.fmpz_mat([O['uvw'[a.axis]][i0]for i0 in H]).rank()if H else 0
 parts.append(dict(basis_indices=I,native=H,dictionary=Y[j0],target_dim=d))
print('exact components',[(len(q['basis_indices']),len(q['native']),len(q['dictionary']),q['target_dim'])
      for q in parts if len(q['basis_indices'])>1],flush=True)
with open(f'FMM-A882-joint-escape-pair-dictionary-free{a.axis}.json','x')as file:
 json.dump(dict(axis=a.axis,bank=bank,complete=True,basis=basis,atoms=[[x,y]for x,y in A],coords=rec,components=parts),
   file,separators=(',',':'));file.write('\n')
