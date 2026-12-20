"""Simultaneous commuting idempotent rebases and a common three-paid-product pencil."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('members',nargs=4,type=int)
p.add_argument('--seconds',type=int,default=80);p.add_argument('--seed',type=int,default=2);p.add_argument('--paid',type=int,default=3);p.add_argument('--relaxed',action='store_true')
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));r=a.paid;Z='uvw'[a.axis]
k,l=[i for i in range(3)if i!=a.axis];u,v='uvw'[k],'uvw'[l];d,e=len(O[u][0]),len(O[v][0]);L=[];X=[];N=0
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
def add(x,V):
 while x:
  i=x.bit_length()-1
  if i not in V:V[i]=x;return True
  x^=V[i]
 return False
def rank(V):
 B={}
 for v in V:add(v,B)
 return len(B)
def fresh():
 global N
 N+=1;return N
AB={}
def AND(x,y):
 p=tuple(sorted([x,y]))
 if p[0]==p[1]:return p[0]
 if p in AB:return AB[p]
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);AB[p]=z;return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));n=len(T0);assert n==313;H=set(a.members)
zf=sorted(set(T0[i][a.axis]for i in H));assert len(zf)>=2
zv=[0,*zf[:2],zf[0]^zf[1]];assert all(i in zv for i in zf)
G=collections.defaultdict(list)
for h,t in enumerate(T0):
 if h not in H:G[t[a.axis]].append(h)
A=[[fresh()for _ in range(d)]for _ in range(r)];B=[[fresh()for _ in range(e)]for _ in range(r)]
Z1=[[fresh(),fresh()]for _ in range(r)]
blocks=[]
for z,g in sorted(G.items()):
 U,V=[[T0[h][p]for h in g]for p in [k,l]];m=len(g)
 assert rank(U)==rank(V)==m
 C=[[[fresh()for _ in g]for _ in g]for _ in range(2)]
 blocks.append(dict(ids=g,z=z,U=U,V=V,C=C))
N1=N
E=[collections.defaultdict(list)for _ in range(2)]
target=[0,0]
for h in H:
 z=zv.index(T0[h][a.axis]);m=pair(T0[h][k],T0[h][l])
 for t in range(2):
  if z>>t&1:target[t]^=m
for Q in blocks:
 g,z,U,V,C=[Q[x]for x in ['ids','z','U','V','C']];m=len(g)
 for i,j in itertools.product(range(m),repeat=2):
  for p0,q0 in itertools.product(bits(U[i]),bits(V[j])):
   for t in range(2):E[t][p0,q0].append(C[t][i][j])
  if not a.relaxed and m>1:
   for t in range(2):
    X.append([-C[t][i][j],*[AND(C[t][i][h],C[t][h][j])for h in range(m)]])
   v0=[AND(C[q][i][h],C[1-q][h][j])for q in range(2)for h in range(m)]
   X.append([-v0[0],*v0[1:]])
for i,j in itertools.product(range(d),range(e)):
 W=[AND(A[t][i],B[t][j])for t in range(r)]
 for k0 in range(2):
  P=[AND(w,Z1[t][k0])for t,w in enumerate(W)]+E[k0][i,j]
  X.append([(1 if target[k0]>>(i*e+j)&1 else -1)*P[0],*P[1:]])
for i in range(1,r):
 P=fresh();L.append([P]);BB=[]
 for x,y in zip(A[i-1][::-1],A[i][::-1]):
  BB.append(AND(P,AND(-x,y)));P=AND(P,-parity([x,y]))
 L.append(BB+[P])
stem=f'FMM-A742-commuting-group-free{a.axis}-H{"-".join(map(str,a.members))}-r{r}-seed{a.seed}'+('-relaxed'if a.relaxed else '')
f=Path(stem)
with f.with_suffix('.xcnf').open('x')as file:
 print('p cnf',N,len(L)+len(X),file=file)
 for z in L:print(*z,0,file=file)
 for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,N1+1))),'--onlysampling','--maxsol','1',str(f.with_suffix('.xcnf'))]
try:
 zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
with f.with_suffix('.log').open('x')as file:file.write(text)
model=[];out=[];status='incomplete'
def inverse_rows(W):
 B={}
 for j,x in enumerate(W):
  c=1<<j
  while x:
   i=x.bit_length()-1
   if i not in B:B[i]=(x,c);break
   u,v=B[i];x^=u;c^=v
  assert x
 R=[0]*len(W)
 for j in range(len(W)):
  x=1<<j;c=0
  while x:
   i=x.bit_length()-1;u,v=B[i];x^=u;c^=v
  for i in bits(c):R[i]|=1<<j
 return R
for line in text.splitlines():
 if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
 if not line.startswith('v '):continue
 model.extend(map(int,line.split()[1:]))
 if len(model)!=N1+1 or model[-1]:continue
 P=set(x for x in model if x>0);model=[]
 X0,Y0=[[mask(i for i,j in enumerate(W)if j in P)for W in Z]for Z in [A,B]]
 Z0=[mask(i for i,j in enumerate(W)if j in P)for W in Z1]
 C0=[];sa=[0,0];terms=[];ok=True
 for Q in blocks:
  g,z,U,V,C=[Q[x]for x in ['ids','z','U','V','C']];m=len(g)
  S=[[[int(x in P)for x in row]for row in W0]for W0 in C]
  M=[xsum(pair(U[i],V[j])for i,j in itertools.product(range(m),repeat=2)if S[t][i][j])for t in range(2)]
  sa=[a^b for a,b in zip(sa,M)]
  if any(any(row)for ss in S for row in ss):C0.append(dict(ids=g,correction=S))
  inv=all((sum(S[t][i][k]*S[t][k][j]for k in range(m))%2)==S[t][i][j]for t in range(2)for i,j in itertools.product(range(m),repeat=2))
  comm=all(sum(S[t][i][k]*S[1-t][k][j]for k in range(m)for t in range(2))%2==0 for i,j in itertools.product(range(m),repeat=2))
  if not inv or not comm:ok=False;continue
  rows=[[mask(i for i in range(m)if S[t][i][j])for j in range(m)]for t in range(2)];eig=[];eigval=[];BB={}
  def image(x,R):return xsum(R[i]for i in bits(x))
  for t in range(4):
   Q0=rows[0] if t&1 else [w^(1<<i)for i,w in enumerate(rows[0])]
   Q1=rows[1] if t&2 else [w^(1<<i)for i,w in enumerate(rows[1])]
   for v0 in Q1:
    w=image(v0,Q0)
    if add(w,BB):eig.append(w);eigval.append(t)
  assert len(eig)==m
  invr=inverse_rows(eig);r0=0;r1=[0,0]
  for w,v0,c0 in zip(eig,invr,eigval):
   x=xsum(U[i]for i in bits(w));y=xsum(V[i]for i in bits(v0))
   rr=[0]*3;rr[k]=x;rr[l]=y;rr[a.axis]=z^zv[c0]
   if all(rr):terms.append(rr)
   s0=pair(x,y);r0^=s0
   for t in range(2):
    if c0>>t&1:r1[t]^=s0
  assert r0==xsum(pair(x,y)for x,y in zip(U,V)) and r1==M
 assert [u^v for u,v in zip(target,sa)]==[xsum(pair(x,y)for x,y,t in zip(X0,Y0,Z0)if t>>i&1)for i in range(2)]
 ans=dict(paid=[[list(bits(x)),list(bits(y)),z]for x,y,z in zip(X0,Y0,Z0)],blocks=C0,all_joint_idempotent=ok)
 if ok:
  for x,y,z in zip(X0,Y0,Z0):
   if x and y and z:
    rr=[0]*3;rr[k]=x;rr[l]=y;rr[a.axis]=zv[z];terms.append(rr)
  truth={(7*i+k0,9*k0+j,7*j+i)for i,k0,j in itertools.product(range(7),range(7),range(9))}
  D=set()
  for w in terms:D.symmetric_difference_update(itertools.product(*[list(bits(x))for x in w]))
  assert D==truth and len(terms)<=309+r
  T=dict(n=O['n'],m=len(terms))
  for i,s in enumerate('uvw'):T[s]=[[int(x[i]>>j&1)for j in range(len(O[s][0]))]for x in terms]
  with open(stem+f'-F2-exact{len(terms)}.json','x')as file:json.dump(T,file,separators=(',',':'));file.write('\n')
  ans['exact_F2_rank']=len(terms)
 out.append(ans)
print(a.axis,a.members,'relaxed',a.relaxed,status,'solutions',len(out),[(q['all_joint_idempotent'],q.get('exact_F2_rank'))for q in out],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,members=a.members,relaxed=a.relaxed,solutions=out),file,indent=2);file.write('\n')
