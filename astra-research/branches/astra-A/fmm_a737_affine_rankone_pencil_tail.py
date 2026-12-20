"""Repair a fixed affine rank-two pencil slice with a shared dyad; exact full F2 verification."""
import argparse,collections,itertools,json,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('source');p.add_argument('--index',type=int,default=0);p.add_argument('--seconds',type=int,default=35);p.add_argument('--maxsol',type=int,default=4);p.add_argument('--seed',type=int,default=2)
a=p.parse_args()
W=json.load(open(a.source));S=W['solutions'][a.index];ax=W['axis'];H=S['affected'];pat1=S['required_coefficients']
O=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'));s,t=[i for i in range(3)if i!=ax];u,v='uvw'[s],'uvw'[t];d,e=len(O[u][0]),len(O[v][0]);n=313
def bits(x):
 while x:z=x&-x;yield z.bit_length()-1;x^=z
def mask(X):return sum(1<<j for j in X)
def bt(V):return mask(i for i,x in enumerate(V)if x%2)
def pair(u,v):return sum(v<<(i*e)for i in bits(u))
def xsum(G):
 x=0
 for u in G:x^=u
 return x
X1,Y1=[[mask(v)for v in S[k]]for k in ('first','second')]
assert len(X1)==len(Y1)==2 and len(set(X1))==len(set(Y1))==2 and all(X1+Y1)
C1=S['frozen_anchor_update_patterns'];R=[pair(bt(x),bt(y))for x,y in zip(O[u],O[v])];M1=xsum(R[i]for i in range(n)if C1[i]);assert M1==pair(X1[0],Y1[0])^pair(X1[1],Y1[1])
zh=[bt(O['uvw'[ax]][i])for i in H];T=sorted(set(zh)|{x^y for x,y in itertools.combinations(zh,2)}-{0});T=list(set(T)-{0});assert len(T)==3
# Choose one other independent free coefficient pattern and its literal dual vectors.
codes=[(x,y,[(int(q in (x,x^y)),int(q in (y,x^y)))for q in zh])for x,y in itertools.permutations(sorted(T),2)]
g=[(x,y,[b for aa,b in V])for x,y,V in codes if tuple(aa for aa,b in V)==tuple(pat1)];assert len(g)==2
z1,z2,pat2=g[0]
support={};D={}
for h,r in enumerate(R):
 for j in bits(r):support.setdefault(j,[]).append(h)
for xx,yy in itertools.product([X1[0],X1[1],X1[0]^X1[1]],[Y1[0],Y1[1],Y1[0]^Y1[1]]):
 w=pair(xx,yy);z=M1^w;rows=[(z>>(i*e))&((1<<e)-1)for i in range(d)];U=set(rows)-{0}
 if len(U)==1:
  u1=next(iter(U));u0=mask(i for i,t0 in enumerate(rows)if t0);D[w]=(u0,u1,xx,yy)
assert len(D)==6 # six ordered decompositions over F2.
F0=json.load(open(f'FMM-A735-full-physical-raw-rankone-axis{ax}-min1-seed2.json'));assert F0['status']=='unsatisfiable'
result=[]
def candidate(C2,paid):
 terms=[]
 zv=[0,z1,z2,z1^z2]
 for h in range(n):
  if h in H:continue
  Q0=[bt(O[p][h])for p in 'uvw'];Q0[ax]^=zv[C1[h]+2*C2[h]]
  if all(Q0):terms.append(Q0)
 for x,y,z in paid:
  Q0=[0]*3;Q0[ax]=zv[z];Q0[s]=x;Q0[t]=y
  if all(Q0):terms.append(Q0)
 truth={(7*i+k,9*k+j,7*j+i)for i,k,j in itertools.product(range(7),range(7),range(9))}
 out=set()
 for T0 in terms:out.symmetric_difference_update(itertools.product(*[list(bits(i))for i in T0]))
 assert out==truth and len(terms)<=312
 D0=dict(n=O['n'],m=len(terms))
 for i,k in enumerate('uvw'):D0[k]=[[int(v[i]>>j&1)for j in range(len(O[k][0]))]for v in terms]
 return D0
stem=f'FMM-A737-affine-rankone-tail-free{ax}-H{"-".join(map(str,H))}-seed{a.seed}' + (f'-matrix{a.index}' if 'A738' in a.source else '')
for z1b,z2b,pat2b in g:
 for U in F0['verified_solutions']:
  if [int(h in U['anchors'])for h in H]!=pat2b:continue
  C2=[int(i in U['anchors'])for i in range(n)]
  z1,z2=z1b,z2b
  T0=candidate(C2,[(x,y,1)for x,y in zip(X1,Y1)]+[(mask(U['first']),mask(U['second']),2)])
  result.append(dict(status='satisfiable',inherited_rankone=True,exact_rank=T0['m']))
  with open(stem+'-direct-F2-exact.json','x')as file:json.dump(T0,file,separators=(',',':'));file.write('\n')
  break
 if result:break
z1,z2,pat2=g[0]
for j,(shared,(a1,b1,a3,b3)) in enumerate(D.items()):
 if result and result[-1]['status']=='satisfiable':break
 N=d+e+n;L=[];X=[]
 for i,h in enumerate(H):L.append([(d+e+h+1)*(1 if pat2[i] else -1)])
 L.extend([list(range(1,1+d)),list(range(1+d,1+d+e))])
 for i,k in itertools.product(range(d),range(e)):
  x=i+1;y=d+k+1;t0=i*e+k;N+=1;z=N
  L.extend([[-z,x],[-z,y],[-x,-y,z]])
  X.append([z if shared>>t0&1 else -z,*[d+e+h+1 for h in support.get(t0,())]])
 f=Path(stem+f'-shared{j}')
 with f.with_suffix('.xcnf').open('x')as file:
  print('p cnf',N,len(L)+len(X),file=file)
  for z in L:print(*z,0,file=file)
  for z in X:print('x'+str(z[0]),*z[1:],0,file=file)
 cmd=['../astra-F/sat-local/cms/build/cryptominisat5','--maxtime',str(a.seconds),'--random',str(a.seed),'--verb','0','--sampling',','.join(map(str,range(1,d+e+n+1))),'--onlysampling','--maxsol',str(a.maxsol),str(f.with_suffix('.xcnf'))]
 try:
  zz=subprocess.run(cmd,capture_output=True,text=True,timeout=a.seconds+10);text=zz.stdout+zz.stderr
 except subprocess.TimeoutExpired as e0:text=(e0.stdout or b'').decode()+'\nTIMEOUT\n'
 with f.with_suffix('.log').open('x')as file:file.write(text)
 status='incomplete';model=[];out=[]
 for line in text.splitlines():
  if line in ('s UNSATISFIABLE','s SATISFIABLE','s UNKNOWN'):status=line[2:].lower()
  if not line.startswith('v '):continue
  model.extend(map(int,line.split()[1:]))
  if len(model)!=d+e+n+1 or model[-1]:continue
  P=set(t for t in model if t>0);model=[]
  a2=mask(i for i in range(d)if i+1 in P);b2=mask(i for i in range(e)if d+i+1 in P);C2=[int(d+e+i+1 in P)for i in range(n)]
  assert [C2[h]for h in H]==pat2 and xsum(R[i]for i in range(n)if C2[i])==shared^pair(a2,b2)
  T0=candidate(C2,[(a1,b1,1),(a3,b3,3),(a2,b2,2)])
  with open(stem+f'-shared{j}-F2-exact{T0["m"]}-{len(out)}.json','x')as file:json.dump(T0,file,separators=(',',':'));file.write('\n')
  out.append(dict(first=list(bits(a2)),second=list(bits(b2)),rank=T0['m'],support=[i for i,x in enumerate(C2)if x]))
 result.append(dict(status=status,shared=j,solutions=out))
 print(ax,H,j,status,len(out),flush=True)
 if out:break
with open(stem+'.json','x')as file:json.dump(dict(axis=ax,helpers=H,pattern1=pat1,pattern2=pat2,outcomes=result),file,indent=2);file.write('\n')
