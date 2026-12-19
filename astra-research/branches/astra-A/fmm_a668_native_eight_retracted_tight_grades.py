"""Exact shared grade 0–2 using relation kernels, with projected three-way join."""
import json,itertools,sys,time
from collections import defaultdict,Counter
from fmm_a481_macro_one_block_flag_projection import makemacro
from fmm_a478_coupled_macro_substitution_closure import rank

C=json.load(open('FMM-A646-native-eight-heterogeneous-exterior-census.json'))['classes']
O={tuple(r)for r in json.load(open('FMM-A653-native-eight-independent-aggregate.json'))['unresolved']}
T0=json.load(open('FMM-A467-local-mm-core-physical-gauge-orbits.json'))['cores'][3]['canonical_slots']
def add(B,v,c=0):
 while v:
  i=v.bit_length()-1
  if i not in B:B[i]=v,c;return None
  z,y=B[i];v^=z;c^=y
 return c
def rem(B,v):
 for i in sorted(B,reverse=True):
  if v>>i&1:v^=B[i][0]
 return v
def basis(X):
 B={}
 for v in X:add(B,v)
 return [z for z,w in B.values()]
def kernel(X):
 B={};K=[]
 for j,x in enumerate(X):
  y=add(B,x,1<<j)
  if y is not None:K.append(y)
 return K
def xi(x):
 while x:
  z=x&-x;yield z.bit_length()-1;x^=z
def xsum(a,I):
 u=0
 for i in xi(a):u^=I[i]
 return u
def kword(b,x,d):
 return sum(x<<(d*j)for j in xi(b))
def tword(x,b,y,dx,dy,c=4):
 z=kword(b,y,dy)
 return sum(z<<(c*dy*j)for j in xi(x))
def canon2(a,b):
 if a<b:a,b=b,a
 b=min(b,a^b)
 a=min(a,a^b)
 if a<b:a,b=b,a
 return a,b

class Limit(Exception):pass
def compute(H,d0,d1,p,R,s,deadline,c):
 assert 3<=c<=4 and p in (1,2)
 import math
 m=math.comb(c-1,p)
 X=[x for x in range(1<<c)if x.bit_count()==p];Y=[x for x in range(1<<c)if x.bit_count()==p+1];J={y:j for j,y in enumerate(Y)}
 F=[0]*(d0*len(X));Q0=[0]*d0
 for a,b,w in H:
  for i in xi(a):
   Q0[i]^=kword(b,w,d1)
   for o,x in enumerate(X):
    for j in xi(b&~x):F[o*d0+i]^=w<<(d1*J[x|(1<<j)])
 B={};[add(B,x)for x in F];assert len(B)==R
 P={};At=defaultdict(lambda:defaultdict(set));active={}
 for b in range(1,1<<c):
  # Choose three literal independent wedge columns; their quotient images determine the grade.
  H0=[sum(1<<J[x|(1<<j)]for j in xi(b&~x))for x in X]
  Y0={};Cols=[]
  for h in H0:
   if add(Y0,h) is None:Cols.append(h)
  assert len(Cols)==m
  L=[[rem(B,sum(1<<(d1*k+u)for k in xi(c)))for u in range(d1)]for c in Cols]
  D=len(Y)*d1
  K=kernel([sum(L[i][j]<<(D*i)for i in range(m))for j in range(d1)])
  P[b]=K;active[b]=L
 if s==0:
  return P,At,Q0
 if s>=1:
  for b,L in active.items():
   D=len(Y)*d1
   for q in range(1,1<<m):
    k=(q&-q).bit_length()-1
    V=kernel([sum((L[j][u]^(L[k][u]if (q>>j)&1 else 0))<<(D*j)for j in range(m))for u in range(d1)])
    Q={}
    for v in V:add(Q,xsum(v,L[k]),v)
    H=[(0,0)]
    if len(Q)>19:raise Limit(('wide line image',b,len(Q)))
    for g,v in Q.values():H.extend([(c^g,x^v)for c,x in H])
    for g,v in H[1:]:At[(g,)][b].add(v)
   if time.monotonic()>deadline:raise Limit(('line atoms',b))
 if s>=2:
  for b,L in active.items():
   D=len(Y)*d1;mask=(1<<D)-1
   for a,t in itertools.combinations(range(m),2):
    k=3-a-t
    for z in range(4 if m==3 else 1):
     V=kernel([L[k][u]^(L[a][u]if z&1 else 0)^(L[t][u]if z&2 else 0)for u in range(d1)]) if m==3 else [1<<i for i in range(d1)]
     Q={}
     for v in V:add(Q,xsum(v,L[a])|(xsum(v,L[t])<<D),v)
     if len(Q)>19:raise Limit(('wide plane image',b,len(Q)))
     H=[(0,0)]
     for g,v in Q.values():H.extend([(c^g,x^v)for c,x in H])
     for g,v in H[1:]:
      gg,gh=g&mask,g>>D
      if gg and gh and gg!=gh:At[canon2(gg,gh)][b].add(v)
   if time.monotonic()>deadline:raise Limit(('plane atoms',b))
 return P,At,Q0
def profiles(H,d0,d1,p,R,s,deadline,c=4):
 P,A,T=compute(H,d0,d1,p,R,s,deadline,c)
 S0={};[add(S0,kword(b,u,d1))for b,Us in P.items()for u in Us]
 J=[rem(S0,t)for t in T]
 Rt=rank(J)
 D={g:{b:basis(U)for b,U in c.items()}for g,c in A.items()}
 G=[{()},set(x for x in A if len(x)==1),set(x for x in A if len(x)==2)]
 if s>=2:
  L=[u for u, in G[1]]
  G[2]|={canon2(a,b)for a,b in itertools.combinations(L,2)}
 C=Counter();Out=[]
 for r in range(s+1):
  for g in G[r]:
   cols=[g] if r else []
   if r==2:
    a,b=g;cols.extend([(a,),(b,),(a^b,)])
   B=defaultdict(list)
   for u in cols:
    for b,Z in D.get(u,{}).items():B[b].extend(Z)
   if sum(len(v)for v in B.values())<Rt:continue
   F={}
   for b,Z in B.items():
    for u in Z:add(F,rem(S0,kword(b,u,d1)))
   if any(rem(F,u)for u in J):continue
   Out.append((g,{b:basis(P[b]+B[b])for b in P}));C[r]+=1
   if len(Out)>100000:raise Limit(('too many successful profiles',r))
  if time.monotonic()>deadline:raise Limit(('profile generation',r))
 return Out, [len(G[r])for r in range(s+1)],dict(C)

if __name__=='__main__':
 O={tuple(r)for r in json.load(open('FMM-A667-native-eight-retracted-exterior-raw-audit.json'))['unresolved']}
 Q=json.load(open('FMM-A663-native-eight-retracted-exterior-input.json'));V={}
 for l in open('FMM-A663-native-eight-retracted-exterior-search-CORRECTED.log'):
  if not l.startswith('BEST '):continue
  i,k,g,a,c,p,r,s,*H=map(int,l.split()[1:])
  if s<0 or s>2 or c not in (3,4) or not any(tuple(x)in O for x,q in C[i]['members']):continue
  w=(s,-g,c,a,p,r,tuple(H),k)
  L=V.setdefault(i,[])
  if w not in L:L.append(w)
 R=[]
 for i,L in sorted(V.items(),key=lambda z:min(z[1])):
  for s,g,c,a,p,r,J,k in sorted(L)[:6]:
   X=Q[k];assert X['case']==i and X['gain']==-g
   d=X['dims'];M=X['terms'];axes=[j for j in range(3)if j!=a]
   da,dc=[d[j]for j in axes];cut=lambda x:sum(((x&q).bit_count()%2)<<j for j,q in enumerate(J))
   G=[(x[axes[0]],cut(x[a]),x[axes[1]])for x in M];H=[(y,b,x)for x,b,y in G]
   t=0
   for x,b,y in G:t^=tword(x,b,y,da,dc,c)
   L0=[];due=time.monotonic()+13
   try:
    for side in (0,1):
     F,di,dj,p0=(G,da,dc,p)if side==0 else(H,dc,da,c-1-p)
     A,N,Cn=profiles(F,di,dj,p0,r,0,due,c);L0.append(A)
    A=L0[0];B=L0[1]
    if s>0:
     A,NA,CA=profiles(G,da,dc,p,r,2 if s==2 and B else 1,due,c)
     B,NB,CB=profiles(H,dc,da,c-1-p,r,2 if s==2 and L0[0]else 1,due,c)
    N=0;ok=[]
    for a0,V0 in A:
     for b0,V1 in B:
      if len(a0)+len(b0)>s:continue
      E={}
      for b in range(1,1<<c):
       for x in V1.get(b,()):
        for y in V0.get(b,()):add(E,tword(x,b,y,da,dc,c))
      N+=1
      if not rem(E,t):ok.append((a0,b0,len(E)))
      if time.monotonic()>due:raise Limit('joint')
    print('CASE',i,k,s,-g,c,p,r,len(A),len(B),N,len(ok),flush=True)
    R.append(dict(case=i,k=k,charge=-g,axis=a,projection=J,compressed=c,exterior=p,exact_rank=r,slack=s,join_count=N,survivors=ok,closed=not ok))
    if not ok:break
   except Limit as e:
    print('CAP',i,k,e.args,flush=True)
    R.append(dict(case=i,k=k,limit=e.args,closed=False))
 with open('FMM-A668-native-eight-retracted-tight-grades.json','x')as f:json.dump(R,f,indent=2);f.write('\n')
