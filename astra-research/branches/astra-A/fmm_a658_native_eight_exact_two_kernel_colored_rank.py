"""Small colored affine kernels: exact opposite-palette consistency and total rank optimization."""
import json,itertools,time,functools
from collections import defaultdict,Counter
from fmm_a656_native_eight_near_tight_small_grade_closure import C,T0,makemacro,profiles,kword,tword,add,rem,rank,xi,xsum,basis,kernel
try:import z3
except ImportError:z3=None

R=json.load(open('FMM-A656-native-eight-near-tight-small-grade-closure.json'))
Q=json.load(open('FMM-A657-native-eight-projected-color-rank-cuts.json'))
def annihilator(V,d):
 return kernel([sum(((x>>i)&1)<<j for j,x in enumerate(V))for i in range(d)])
def rowmask(V,z):
 return sum(((v&z).bit_count()%2)<<j for j,v in enumerate(V))
def constraints(U,W,d,K,O):
 E=[];E0={};oo=[sum(((a>>j)&1)<<i for i,a in enumerate(O))for j in range(len(U))]
 for i,(b,u) in enumerate(U):
  l=sum(((k>>i)&1)<<j for j,k in enumerate(K))
  for q in annihilator(W[b],d):
   x=sum(q<<(d*j)for j in xi(l));rhs=(q&oo[i]).bit_count()%2
   E.append((x,rhs));ok=add(E0,x,rhs)
   if ok==1:return E0,E,oo,False
 return E0,E,oo,True
def affine(E,d):
 piv=set(E)
 L=[]
 for i in range(d+1):
  if i<d and i in piv:continue
  x=(1<<i)if i<d else 0
  for j,(z,y) in sorted(E.items()):
   if ((z&x).bit_count()%2)^(y if i==d else 0):x^=1<<j
  L.append(x)
 return L[-1],L[:-1]
def minr(U,K,O,d,E,secs):
 m=len(K);mask=(1<<d)-1
 const,V=affine(E,m*d)
 sig=[sum(((k>>i)&1)<<j for j,k in enumerate(K))for i in range(len(U))]
 L=defaultdict(list)
 for i,(b,u) in enumerate(U):L[b].append(i)
 def replay(x):
  M=[(x>>(d*j))&mask for j in range(m)]
  out={b:rank([O[i]^xsum(sig[i],M)for i in ids])for b,ids in L.items()}
  return sum(out.values()),out
 if len(V)<=18:
  x=const;best=10**9;arg=None;H=Counter()
  for j in range(1<<len(V)):
   if j:x^=V[(j&-j).bit_length()-1]
   p,R=replay(x);H[p]+=1
   if p<best:best=p;arg=x
  return dict(kind='complete enumeration',free=len(V),minimum=best,solution=arg,histogram=H,ranks=replay(arg)[1])
 if z3 is None:return dict(kind='no z3',free=len(V))
 S=z3.Solver();S.set(timeout=int(secs*1000));Z=[z3.Bool('z'+str(i))for i in range(len(V))]
 def eq(x,w):
  ids=[Z[i]for i,v in enumerate(V)if (x&v).bit_count()%2]
  c=(w^((x&const).bit_count()%2))
  if not ids:return z3.BoolVal(c==0)
  return (functools.reduce(z3.Xor,ids)==bool(c))if len(ids)>1 else ids[0]==bool(c)
 extra=[];base=0
 for b,ids in L.items():
  F={};B={}
  for i in ids:
   t=add(F,sig[i],O[i])
   if t is not None:add(B,t)
  base+=len(B);U=list(F.values());p=len(U)
  if not p:continue
  W=annihilator([v for v,_ in B.values()],d)
  def zero(v,w):
   return z3.And([eq(sum(q<<(d*j)for j in xi(v)),(w&q).bit_count()%2) for q in W])
  Zero=[zero(xsum(q,[x for x,y in U]),xsum(q,[y for x,y in U]))for q in range(1,1<<p)]
  assert p<=2
  extra.append((z3.Not(z3.Or(Zero)),1))
  if p==2:extra.append((z3.Not(z3.And(Zero)),1))
 if 31-base<0:return dict(kind='forced ranks',free=len(V),minimum=base)
 if extra:S.add(z3.PbLe(extra,31-base))
 status=S.check()
 if status==z3.sat:
  MD=S.model();x=const
  for i,z in enumerate(Z):
   if z3.is_true(MD.eval(z,model_completion=True)):x^=V[i]
  r,w=replay(x);assert r<=31
  return dict(kind='sat colored rank',free=len(V),minimum_upper=r,solution=x,ranks=w)
 return dict(kind=str(status),free=len(V),base=base,remaining_terms=31-base)

if __name__=='__main__':
 O=[]
 for rr in R:
  if not rr.get('survivors'):continue
  i=rr['case'];x=C[i];I=x['rep'];Q0=x['certificate']; d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]]
  j=Q0['axis'];a,b=[i for i in range(3)if i!=j];F=Q0['projection'];s=31*Q0['scale']-Q0['matrix_rank']
  def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
  H=[(v[a],cut(v[j]),v[b])for v in M];di,dj,p,R0=d[a],d[b],Q0['exterior'],Q0['matrix_rank']
  deadline=time.monotonic()+80
  A={g:D for g,D in profiles(H,di,dj,p,R0,s,deadline)[0]}
  rev=[(y,b,x)for x,b,y in H]
  B={g:D for g,D in profiles(rev,dj,di,3-p,R0,s,deadline)[0]}
  for W in Q:
   if W['case']!=i:continue
   g,h=W['profile'];aa=A[tuple(g)];bb=B[tuple(h)]
   U,V=W['solves'];n=0 if len(U[5])<len(V[5])else 1
   X=U if n==0 else V;Y=bb if n==0 else aa;d=dj if n else di
   D0,K,B0=X[4:];E,L,row,status=constraints(D0,Y,d,K,B0)
   p0=dict(case=i,profile=[g,h],side=n,kernel=len(K),linear_rank=len(E),linear_consistent=status)
   if status and len(K)<=2:p0.update(minr(D0,K,row,d,E,12))
   print(p0,flush=True);O.append(p0)
 with open('FMM-A658-native-eight-exact-two-kernel-colored-rank.json','x')as f:json.dump(O,f,indent=2);f.write('\n')
