"""Exact 2-adic chart for small repair packets; fixes literal product-entry gauges."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from math import prod,gcd,isqrt
from collections import Counter
import json
p=Path(__file__).parent
A=json.loads((p.parent/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]['ambient']
P='verify_F441_binary_five_'
D=json.loads((p/(P+'packet_census.json')).read_text())+[json.loads((p/(P+'defect_one_census.json')).read_text())[1]]
def mod(u,m):
 u=Q(u);return u.numerator*pow(u.denominator,-1,m)%m
def rr(x,M):
 x%=M;lim=isqrt(M//2)
 if x<=lim:return Q(x)
 if M-x<=lim:return Q(x-M)
 a,b=M,x;c,d=0,1
 while abs(b)>lim:
  p0=a//b;a,b=b,a-p0*b;c,d=d,c-p0*d
 if not d or abs(d)>lim or gcd(abs(b),abs(d))!=1 or (b-x*d)%M:raise ValueError((x,b,d))
 return Q(b,d)
def chart(d):
 ds=d['dims'];J=d['current_slots'];proj=d['projection']
 U=[[[Q(A[h][a][x])for x in proj[a]]for a in range(3)]for h in J]
 T=[tuple(sum(mod(v,2)<<i for i,v in enumerate(f))for f in s)for s in U]
 E=d.get('exact',d.get('solutions'))
 assert sorted(E[0])==[list(t)for t in sorted(T)],(E,T)
 piv=[tuple((v&-v).bit_length()-1 for v in s[:2])for s in T]
 for S,(k,l) in zip(U,piv):
  a,b=S[0][k],S[1][l];assert mod(a*b,2)==1
  S[0]=[x/a for x in S[0]];S[1]=[x/b for x in S[1]];S[2]=[x*a*b for x in S[2]]
 prim={(j,a,v)for j,q in enumerate(piv)for a,v in enumerate(q)}
 var=[(j,a,i)for j in range(5)for a in range(3)for i in range(ds[a])if (j,a,i)not in prim]
 X=list(product(*(range(n)for n in ds)))
 def atoms(V):
  S=[[[1]*q for q in ds]for j in range(5)]
  for (j,a,i),v in zip(var,V):S[j][a][i]=v
  return S
 def reconstruct(V):
  S=atoms(V)
  return [sum(prod(t[a][x[a]]for a in range(3))for t in S)for x in X]
 c0=[U[j][a][i]for j,a,i in var]
 Y=d['projected'];assert reconstruct(c0)==Y
 c2=[mod(q,2)for q in c0];S=atoms(c2)
 cols=[sum((x[a]==i and prod(S[j][b][x[b]]for b in range(3)if b!=a))<<k for k,x in enumerate(X))for j,a,i in var]
 def lin(order):
  bas={}
  for j in order:
   u,v=cols[j],1<<j
   while u:
    b=(u&-u).bit_length()-1
    if b not in bas:bas[b]=(u,v);break
    e,f=bas[b];u^=e;v^=f
  return bas
 def express(z,bas):
  t=0
  while z:
   b=(z&-z).bit_length()-1
   if b not in bas:return None
   e,f=bas[b];z^=e;t^=f
  return t
 full=lin(range(len(var)));rank=len(full)
 print('packet',d['helpers'],'nvars',len(var),'rank',rank,flush=True)
 g=[j for j,t in enumerate(var)if t[1]==2 and len(lin([k for k in range(len(var))if k!=j]))==rank]
 print('C gauges',[(j,var[j],str(c0[j]))for j in g],flush=True)
 if rank==len(var):
  print('full rank; unique lift equals original',flush=True)
 if len(var)-rank!=1:return None
 def lift(k,t,stop=260):
  s=c2[:];bas=lin([j for j in range(len(var))if j!=k]);assert len(bas)==rank and mod(t,2)==s[k]
  M=2
  for lev in range(2,stop+1):
   a=mod((Q(t)-s[k])/M,2)
   s[k]+=a*M
   f=reconstruct(s);R=0
   for i,(u,v)in enumerate(zip(Y,f)):
    assert (u-v)%M==0
    R|=((u-v)//M%2)<<i
   V=express(R,bas)
   if V is None:return None
   for j in range(len(var)):
    if V>>j&1:s[j]+=M
   M*=2
   if lev%16==0:
    try:v=[rr(a,M)for a in s]
    except ValueError:continue
    if v[k]==t and reconstruct(v)==Y:return v
  return None
 return var,c0,c2,g,lift,rank
Z=[]
for d in D:
 h=chart(d)
 if h is None:continue
 var,c0,c2,g,lift,rank=h
 if not g:continue
 k=g[0]
 W=[]
 for t in range(c2[k]-32,c2[k]+34,2):
  x=lift(k,t)
  if x is None:
   print('failed',d['helpers'],k,t,flush=True)
  else:W.append((t,list(map(str,x))))
 Z.append(dict(helpers=d['helpers'],vars=var,k=k,even_offset=c2[k],source=list(map(str,c0)),rank=rank,samples=W))
(p/'scout_F442_packet_univariate_hensel.json').write_text(json.dumps(Z,indent=2)+'\n')
