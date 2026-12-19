"""Join the far 4-space and close 2-space through the same actual compressed color."""
from collections import defaultdict, Counter
import json
from fmm_a478_coupled_macro_substitution_closure import rank

C=23
def add(X,v):
 while v:
  i=v.bit_length()-1
  if i not in X:X[i]=v;return
  v^=X[i]
def rem(X,v):
 for i in sorted(X,reverse=True):
  if v>>i&1:v^=X[i]
 return v
def basis(V):
 A={}
 for x in V:add(A,x)
 return list(A.values())
def dyad(a,b,c):
 z=0
 while a:
  i=(a&-a).bit_length()-1;a^=1<<i
  d=b
  while d:
   j=(d&-d).bit_length()-1;d^=1<<j
   z^=c<<(18*(5*i+j))
 return z
F={};Fr=defaultdict(list)
for line in open('FMM-A640-native-seven-far-shared-four-grade.log'):
 key,*p=line.split()
 if key=='GRADE' and p[0:2]==['23','4']:assert p[3]=='1'
 if key=='PASS':
  i,d,n,*_=map(int,p);assert i==23 and d==4 and n==1
 if key=='TERM':
  i,d,n,b,a=map(int,p);assert i==23 and d==4
  Fr[b].append(a)
with open('FMM-A619-seven-native-rank156-packet-input.txt') as f:
 n=int(next(f));q,a,b,p,r,nt=map(int,next(f).split());assert q==C and a==20 and b==18 and r==156
 T=[tuple(map(int,next(f).split()))for _ in range(nt)]
tt=0
for t in T:tt^=dyad(*t)
Fr={b:basis(L) for b,L in Fr.items()}
res=[];H=Counter()
for ln in open('FMM-A619-seven-native-rank156-grade-subspaces.log'):
 args=ln.split(' ',7)
 if args[:4]!=['PASS','23','0','2']:continue
 q,d,n=map(int,args[4:7]);assert d==18
 data=list(map(int,args[7].split()));assert len(data)==n*2
 S=defaultdict(list)
 for h,l in zip(data[::2],data[1::2]):
  z=(h<<64)|l;mask=(1<<d)-1
  b=sum(bool(z>>(i*d)&mask)<<i for i in range(5));i=(b&-b).bit_length()-1
  c=z>>(i*d)&mask
  assert z==sum(c<<(k*d) for k in range(5) if b>>k&1)
  S[b].append(c)
 M={};dim=[]
 for b,U in Fr.items():
  V=basis(S[b]);dim.append((b,len(U),len(V)))
  for a in U:
   for c in V:add(M,dyad(a,b,c))
 residue=rem(M,tt);in_span=not residue
 H[len(M), in_span]+=1
 res.append(dict(close_grade=q,rank=len(M),in_span=in_span,leading_unspanned_coefficient=residue.bit_length()-1,common_label_dimensions=dim))
assert len(res)==136
print('FAR',[(b,len(v))for b,v in sorted(Fr.items())]);print('HIST',H)
with open('FMM-A641-native-seven-four-two-incidence.json','x') as out:
 json.dump(dict(rep=C,target_support=tt.bit_count(),candidates=res),out,indent=2);out.write('\n')
