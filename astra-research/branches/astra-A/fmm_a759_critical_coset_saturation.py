"""Complete physical rank-one fibers arising from certified critical rank-two matrices."""
import json,itertools,collections,argparse,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=10);p.add_argument('--maxsol',type=int,default=160);p.add_argument('--maxcoset',type=int,default=30)
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=['uvw'[i]for i in range(3)if i!=a.axis]
d,e=len(O[s][0]),len(O[t][0]);n=313
N0=json.load(open(f'FMM-A738-critical-scalar-matrix-enumeration-critical-high-free{a.axis}-r2-seed2.json'));C=list(N0['solutions'])
if a.axis==2:C+=json.load(open('FMM-A744-independent-critical-scalar-axis2-seed9.json'))['solutions']
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
D=[pair(bt(x),bt(y))for x,y in zip(O[s],O[t])]
Q={}
for i,x in reversed(list(enumerate(D))):
 c=1<<i
 while x:
  k=(x&-x).bit_length()-1
  if k not in Q:Q[k]=(x,c);break
  y,b=Q[k];x^=y;c^=b
 assert x
R={}
for j,(x,c) in sorted(Q.items(),reverse=True):
 for u,(y,v) in R.items():
  if x>>u&1:x^=y;c^=v
 R[j]=(x,c)
P=sorted(R);Non={i for i in range(d*e)if i not in R};DU=collections.defaultdict(list)
for j,(x,c) in R.items():
 for k in bits(x^(1<<j)):DU[k].append(j)
def qu(x):
 c=0
 for j,(y,b) in R.items():
  if x>>j&1:x^=y;c^=b
 return x,c
G=collections.defaultdict(dict)
for W in C:
 (u,w),(v,z)=[list(map(mask,W[k]))for k in ('first','second')]
 assert u and w and v and z and u!=w and v!=z
 c0=mask(i for i,x in enumerate(W['frozen_anchor_update_patterns'])if x)
 assert pair(u,v)^pair(w,z)==xsum(D[i]for i in bits(c0))
 for A,B in [((u,v),(w,z)),((u,v^z),(u^w,z)),((u^w,v),(w,v^z))]:
  q,x=qu(pair(*A));q1,y=qu(pair(*B));assert q==q1 and x^y==c0
  if q:G[q].update({A:x,B:y})
L0=[];cosets=[]
def fbranch():
 N=d+e;L=[];P=[]
 for i,j in itertools.product(range(d),range(e)):
  x=i+1;y=d+j+1;N+=1;z=N;P.append(z);L.extend([[-z,x],[-z,y],[z,-x,-y]])
 L.extend([list(range(1,1+d)),list(range(1+d,1+d+e))])
 return N,L,P
for count,(q,W)in enumerate(sorted(G.items(),key=lambda z:(-len(z[1]),z[0]))):
 if count>=a.maxcoset:break
 N,L,V=fbranch()
 A=[]
 for j in sorted(Non):
  z=V[j] if q>>j&1 else -V[j];A.append([z,*[V[t]for t in DU[j]]])
 for (u,v),c in W.items():
  L.append([-(i+1) if u>>i&1 else i+1 for i in range(d)]+[-(d+i+1)if v>>i&1 else d+i+1 for i in range(e)])
 f=Path(f'FMM-A759-critical-coset-axis{a.axis}-{count}')
 with f.with_suffix('.xcnf').open('x')as file:
  print('p cnf',N,len(L)+len(A),file=file)
  for z in L:print(*z,0,file=file)
  for z in A:print('x'+str(z[0]),*z[1:],0,file=file)
 cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random','2','--verb','0','--sampling',','.join(map(str,range(1,d+e+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
 try:
  zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
 except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
 with f.with_suffix('.log').open('x')as file:file.write(text)
 status='incomplete';model=[];n_known=len(W)
 for line in text.splitlines():
  if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
  if not line.startswith('v '):continue
  model.extend(map(int,line.split()[1:]))
  if len(model)!=d+e+1 or model[-1]:continue
  V=set(x for x in model if x>0);model=[]
  u=mask(i for i in range(d)if i+1 in V);v=mask(i for i in range(e)if d+i+1 in V)
  assert u and v and (u,v)not in W
  q0,c=qu(pair(u,v));assert q0==q
  W[u,v]=c
 cosets.append(dict(coset_hex=hex(q),status=status,known=n_known,atoms=[[str(u),str(v),str(c)]for (u,v),c in W.items()]))
 print(a.axis,count,status,n_known,'→',len(W),flush=True)
print('RESULT',a.axis,'cosets',len(G),'tested',len(cosets),'complete',sum(x['status']=='unsatisfiable'for x in cosets),'sizes',[len(x['atoms'])for x in cosets],flush=True)
with open(f'FMM-A759-critical-coset-axis{a.axis}.json','x')as file:json.dump(dict(axis=a.axis,requested=len(G),cosets=cosets),file,indent=2);file.write('\n')
