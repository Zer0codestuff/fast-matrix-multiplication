"""Simultaneous exact group rebasing plus replacement by smaller raw matrix rank."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('members',nargs='+',type=int)
p.add_argument('--seconds',type=int,default=95);p.add_argument('--seed',type=int,default=2);p.add_argument('--relaxed',action='store_true')
a=p.parse_args()
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));r=len(a.members)-1;Z='uvw'[a.axis]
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
def AND(x,y):
 z=fresh();L.extend([[-z,x],[-z,y],[z,-x,-y]]);return z
def parity(V):
 z=fresh();X.append([-z,*V]);return z
T0=list(zip(*(list(map(bt,O[p]))for p in 'uvw')));n=len(T0);assert n==313;z0=T0[a.members[0]][a.axis]
G=collections.defaultdict(list)
for h,t in enumerate(T0):G[t[a.axis]].append(h)
assert sorted(G[z0])==sorted(a.members)
A=[[fresh()for _ in range(d)]for _ in range(r)];B=[[fresh()for _ in range(e)]for _ in range(r)];N0=N
blocks=[]
for z,g in sorted(G.items()):
 if z==z0:continue
 U,V=[[T0[h][p]for h in g]for p in [k,l]];m=len(g)
 assert rank(U)==rank(V)==m
 C=[[fresh()for _ in g]for _ in g]
 blocks.append(dict(ids=g,z=z,U=U,V=V,C=C))
N1=N
E=collections.defaultdict(list);target=0
for h in a.members:target^=pair(T0[h][k],T0[h][l])
for Q in blocks:
 g,z,U,V,C=[Q[x]for x in ['ids','z','U','V','C']];m=len(g)
 for i,j in itertools.product(range(m),repeat=2):
  for p0,q0 in itertools.product(bits(U[i]),bits(V[j])):E[p0,q0].append(C[i][j])
  if not a.relaxed and m>1:X.append([-C[i][j],*[AND(C[i][h],C[h][j])for h in range(m)]])
for i,j in itertools.product(range(d),range(e)):
 W=[AND(A[t][i],B[t][j])for t in range(r)]+E[i,j]
 X.append([(1 if target>>(i*e+j)&1 else -1)*W[0],*W[1:]])
for i in range(1,r):
 P=fresh();L.append([P]);BB=[]
 for x,y in zip(A[i-1][::-1],A[i][::-1]):
  BB.append(AND(P,AND(-x,y)));P=AND(P,-parity([x,y]))
 L.append(BB+[P])
stem=f'FMM-A741-idempotent-group-free{a.axis}-H{"-".join(map(str,a.members))}-seed{a.seed}'+('-relaxed'if a.relaxed else '')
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
 C0=[];sa=0;terms=[];ok=True
 for Q in blocks:
  g,z,U,V,C=[Q[x]for x in ['ids','z','U','V','C']];m=len(g)
  S=[[int(x in P)for x in row]for row in C]
  M=xsum(pair(U[i],V[j])for i,j in itertools.product(range(m),repeat=2)if S[i][j]);sa^=M
  if any(any(row)for row in S):C0.append(dict(ids=g,correction=S))
  inv=all((sum(S[i][k]*S[k][j]for k in range(m))%2)==S[i][j]for i,j in itertools.product(range(m),repeat=2))
  if not inv:ok=False;continue
  rows=[mask(i for i in range(m)if S[i][j])for j in range(m)];eig=[];eigval=[];BB={}
  for k0,cols in [(1,rows),(0,[x^(1<<i)for i,x in enumerate(rows)])]:
   for w in cols:
    if add(w,BB):eig.append(w);eigval.append(k0)
  assert len(eig)==m
  invr=inverse_rows(eig);r0=0;r1=0
  for w,v0,c0 in zip(eig,invr,eigval):
   x=xsum(U[i]for i in bits(w));y=xsum(V[i]for i in bits(v0))
   rr=[0]*3;rr[k]=x;rr[l]=y;rr[a.axis]=z^(z0 if c0 else 0);terms.append(rr)
   r0^=pair(x,y)
   if c0:r1^=pair(x,y)
  assert r0==xsum(pair(x,y)for x,y in zip(U,V)) and r1==M
 assert target^sa==xsum(pair(x,y)for x,y in zip(X0,Y0))
 ans=dict(paid=[[list(bits(x)),list(bits(y))]for x,y in zip(X0,Y0)],blocks=C0,all_idempotent=ok)
 if ok:
  for x,y in zip(X0,Y0):
   if x and y:
    rr=[0]*3;rr[k]=x;rr[l]=y;rr[a.axis]=z0;terms.append(rr)
  truth={(7*i+k0,9*k0+j,7*j+i)for i,k0,j in itertools.product(range(7),range(7),range(9))}
  D=set()
  for w in terms:D.symmetric_difference_update(itertools.product(*[list(bits(x))for x in w]))
  assert D==truth and len(terms)<=312
  T=dict(n=O['n'],m=len(terms))
  for i,s in enumerate('uvw'):T[s]=[[int(x[i]>>j&1)for j in range(len(O[s][0]))]for x in terms]
  with open(stem+f'-F2-exact{len(terms)}.json','x')as file:json.dump(T,file,separators=(',',':'));file.write('\n')
  ans['exact_F2_rank']=len(terms)
 out.append(ans)
print(a.axis,a.members,'relaxed',a.relaxed,status,'solutions',len(out),[(q['all_idempotent'],q.get('exact_F2_rank'))for q in out],flush=True)
with f.with_suffix('.json').open('x')as file:json.dump(dict(status=status,axis=a.axis,members=a.members,relaxed=a.relaxed,solutions=out),file,indent=2);file.write('\n')
