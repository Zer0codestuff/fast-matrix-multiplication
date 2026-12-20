"""Exact rational support selection in newly escaped paired-span components."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
from fractions import Fraction as Q
import flint,z3
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=80);p.add_argument('--cell',type=int,default=14);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));F=json.load(open(f'FMM-A882-joint-escape-pair-dictionary-free{a.axis}.json'));assert F['complete']
D=[49,63,63];n=313;i,j=[k for k in range(3)if k!=a.axis]
def norm(V):
 h=math.lcm(*(Q(x).denominator for x in V))
 A=tuple(int(Q(x)*h)for x in V);g=math.gcd(*A)
 if not g:return A,Q(0)
 if next(x for x in A if x)<0:g=-g
 return tuple(x//g for x in A),Q(g,h)
base=list(zip(*(list(map(tuple,O[k]))for k in 'uvw')))
atoms=[(tuple(u),tuple(v))for u,v in F['atoms']]
pos={(norm(u)[0],norm(v)[0]):k for k,(u,v)in enumerate(atoms)}
coords=[{l:Q(x)for l,x in V}for V in F['coords']]
target={i0:[]for i0 in range(len(F['components']))}
Ac={}
for q,U in enumerate(F['components']):
 for k in U['dictionary']:Ac[k]=q
assert len(Ac)==len(atoms)
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def verify(T):
 C=collections.Counter()
 for W in T:
  X=[[(i,x)for i,x in enumerate(v)if x]for v in W]
  for (i,u),(j,v),(k,w) in itertools.product(*X):C[i,j,k]+=u*v*w
 assert {j:x for j,x in C.items()if x}==truth
def deliver(T,scope):
 assert len(T)<=312
 verify(T)
 f=f'FMM-A883-exact-rational-779-rank{len(T)}-free{a.axis}-{scope}.json'
 with open(f,'x')as file:
  json.dump(dict(n=O['n'],m=len(T),**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*T))}),file,separators=(',',':'));file.write('\n')
 return f
out=[];t0=time.monotonic();found=None
for f in F['bank']:
 W=json.load(open(f));T=list(zip(*[[tuple(Q(x)for x in v)for v in W[k]]for k in 'uvw']))
 S=collections.defaultdict(list)
 for T0 in T:S[Ac[pos[norm(T0[i])[0],norm(T0[j])[0]]]].append(T0)
 for k,V in S.items():
  H=F['components'][k]['native']
  if len(V)<len(H):
   U=[T0 for j0,T0 in enumerate(base)if j0 not in H]+V
   found=deliver(U,'mix')
   print('VERIFIED',found,'source',f,'component',H,flush=True);break
 if found:break
def mkq(q):return z3.Q(q.numerator,q.denominator)
for index,U in sorted(enumerate(F['components']),key=lambda z:(len(z[1]['basis_indices']),len(z[1]['dictionary']))):
 if found or time.monotonic()-t0>=a.seconds:break
 B=U['basis_indices'];H=U['native'];J=U['dictionary'];m=len(B);h=len(H);n1=len(J)
 if h<=1 or len(J)==len(B)or U['target_dim']>=h:continue
 YA=[[Q(O['uvw'[a.axis]][i][t])if i<313 else Q(0)for i in B]for t in range(D[a.axis])]
 R=flint.fmpq_mat([[str(x)for x in y]for y in YA])
 Y,d=R.rref();assert d==U['target_dim']
 Y=[[Q(str(Y[i,j]))for j in range(m)]for i in range(d)]
 F0=[F['basis'][w]for w in B];A0=[k for k in J if k not in F0];n2=len(A0)
 Z=[k for k in J if any(j>=313 for j in coords[k])]
 if not Z:continue
 assert all(coords[k]=={j:Q(1)}for j,k in zip(B,F0))
 t1=time.monotonic()
 s=z3.SolverFor('QF_LRA');s.set(timeout=max(250,int(1000*min(a.cell,a.seconds+t0-t1))))
 S=[z3.Bool('s'+str(k))for k in J];dct=dict(zip(J,S));C={k:[z3.Real(f'z{k}_{j}')for j in range(d)]for k in A0}
 for k in A0:s.add(z3.Implies(z3.Not(dct[k]),z3.And(*[x==0 for x in C[k]])))
 for i0,b in enumerate(B):
  k=F0[i0];G=[(mkq(coords[l][b]),l)for l in A0 if b in coords[l]]
  X0=[mkq(Y[j][i0])-z3.Sum(*[c*C[l][j]for c,l in G])for j in range(d)]
  C[k]=X0;s.add(z3.Implies(z3.Not(dct[k]),z3.And(*[x==0 for x in X0])))
 s.add(z3.PbLe([(v,1)for v in S],h-1),z3.Or(*[dct[k]for k in Z]))
 r=s.check()
 rec=dict(component=index,native=H,basis_dim=m,atoms=n1,nonbasis=n2,target_dim=d,result=str(r),elapsed=time.monotonic()-t1)
 print(a.axis,index,'old',h,'span',m,'atoms',n1,'target',d,'exact',r,'secs',round(rec['elapsed'],2),flush=True)
 out.append(rec)
 if r==z3.sat:
  M=s.model()
  def val(x):
   x=M.eval(x,model_completion=True);return Q(x.numerator_as_long(),x.denominator_as_long())
  C0=[[val(x)for x in C[k]]for k in J]
  idx=flint.fmpq_mat([[str(x)for x in V]for V in Y]).rref()[0]
  K0=[next(j for j,x in enumerate(v)if x)for v in Y]
  G=flint.fmpq_mat([[str(Y[i][j])for i in range(d)]for j in K0])
  V=G.solve(flint.fmpq_mat([[str(w[j])for w in YA]for j in K0]))
  V=[[Q(str(V[i,j]))for j in range(len(YA))]for i in range(d)]
  W=[T0 for k,T0 in enumerate(base)if k not in H]
  for k,c in zip(J,C0):
   if not any(c):continue
   u,v=atoms[k];z=tuple(sum(c[i]*V[i][j]for i in range(d))for j in range(len(YA)))
   U0=[None]*3;U0[i]=u;U0[j]=v;U0[a.axis]=z
   if any(z):W.append(tuple(U0))
  found=deliver(W,'solver')
  print('VERIFIED',found,'component',H,flush=True);break
with open(f'FMM-A883-joint-escape-support-exact-free{a.axis}.json','x')as f:
 json.dump(dict(axis=a.axis,results=out,full_witness=found),f,indent=2);f.write('\n')
print('TOTAL',a.axis,'tested',len(out),'exact witness',found,flush=True)
