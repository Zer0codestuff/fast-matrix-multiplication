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
def tword(x,b,y,dx,dy):
 z=kword(b,y,dy)
 return sum(z<<(4*dy*j)for j in xi(x))
def canon2(a,b):
 if a<b:a,b=b,a
 b=min(b,a^b)
 a=min(a,a^b)
 if a<b:a,b=b,a
 return a,b

class Limit(Exception):pass
def compute(H,d0,d1,p,R,s,deadline):
 assert p in (1,2)
 X=[x for x in range(16)if x.bit_count()==p];Y=[x for x in range(16)if x.bit_count()==p+1];J={y:j for j,y in enumerate(Y)}
 F=[0]*(d0*len(X));Q0=[0]*d0
 for a,b,c in H:
  for i in xi(a):
   Q0[i]^=kword(b,c,d1)
   for o,x in enumerate(X):
    for j in xi(b&~x):F[o*d0+i]^=c<<(d1*J[x|(1<<j)])
 B={};[add(B,x)for x in F];assert len(B)==R
 P={};At=defaultdict(lambda:defaultdict(set));active={}
 for b in range(1,16):
  # Choose three literal independent wedge columns; their quotient images determine the grade.
  H0=[sum(1<<J[x|(1<<j)]for j in xi(b&~x))for x in X]
  Y0={};Cols=[]
  for h in H0:
   if add(Y0,h) is None:Cols.append(h)
  assert len(Cols)==3
  L=[[rem(B,sum(1<<(d1*k+u)for k in xi(c)))for u in range(d1)]for c in Cols]
  D=len(Y)*d1
  K=kernel([L[0][j]|(L[1][j]<<D)|(L[2][j]<<(2*D))for j in range(d1)])
  P[b]=K;active[b]=L
 if s==0:
  return P,At,Q0
 if s>=1:
  for b,L in active.items():
   D=len(Y)*d1
   for q in range(1,8):
    k=(q&-q).bit_length()-1
    V=kernel([sum((L[j][u]^(L[k][u]if (q>>j)&1 else 0))<<(D*j)for j in range(3))for u in range(d1)])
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
   for a,c in itertools.combinations(range(3),2):
    k=3-a-c
    for z in range(4):
     V=kernel([L[k][u]^(L[a][u]if z&1 else 0)^(L[c][u]if z&2 else 0)for u in range(d1)])
     Q={}
     for v in V:add(Q,xsum(v,L[a])|(xsum(v,L[c])<<D),v)
     if len(Q)>19:raise Limit(('wide plane image',b,len(Q)))
     H=[(0,0)]
     for g,v in Q.values():H.extend([(c^g,x^v)for c,x in H])
     for g,v in H[1:]:
      gg,gh=g&mask,g>>D
      if gg and gh and gg!=gh:At[canon2(gg,gh)][b].add(v)
   if time.monotonic()>deadline:raise Limit(('plane atoms',b))
 return P,At,Q0
def profiles(H,d0,d1,p,R,s,deadline):
 P,A,T=compute(H,d0,d1,p,R,s,deadline)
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
 DOC=[]
 for i in [49,9,17,20,43,99,120,124]:
  x=C[i];I=x['rep'];Q=x['certificate']; d,_,M=makemacro(T0,I);d=[4*d[0],3*d[1],4*d[2]]
  j=Q['axis'];a,b=[i for i in range(3)if i!=j];F=Q['projection'];s=31*Q['scale']-Q['matrix_rank'];assert len(F)==4
  def cut(v):return sum(((v&w).bit_count()%2)<<j for j,w in enumerate(F))
  H=[(v[a],cut(v[j]),v[b])for v in M];di,dj,p,R=d[a],d[b],Q['exterior'],Q['matrix_rank'];L={}
  B0=t0=0;deadline=time.monotonic()+35
  try:
   for n,s2 in ((0,0),(1,0),(0,1),(1,1),(0,2),(1,2)):
    if s2>s:continue
    if n==0:L[n,s2]=profiles(H,di,dj,p,R,s2,deadline)
    else:L[n,s2]=profiles([(w,v,u)for u,v,w in H],dj,di,3-p,R,s2,deadline)
    Out,Nn,Cn=L[n,s2];print('SIDE',i,n,s2,Nn,Cn,flush=True)
    if not Out and s2==s:break
   A=L[0,s][0]if(0,s)in L else None;B=L[1,s][0]if(1,s)in L else None
   if A==[] or B==[]:
    print('CLOSED',i,'one side',flush=True);DOC.append(dict(case=i,closed=True,mode='one side'));continue
   tar=0
   for x,b,y in H:tar^=tword(x,b,y,di,dj)
   count=0;hit=[]
   for g,A0 in A:
    for h,B0 in B:
     if len(g)+len(h)>s:continue
     D0={}
     for q in range(1,16):
      for y in A0.get(q,()):
       for x in B0.get(q,()):add(D0,tword(x,q,y,di,dj))
     count+=1
     if not rem(D0,tar):hit.append((g,h,len(D0)))
     if time.monotonic()>deadline:raise Limit(('joint iteration',count))
   print('DONE',i,s,count,len(hit),flush=True);DOC.append(dict(case=i,closed=not hit,mode='joint',profile_tests=count,survivors=hit))
  except Limit as e:
   print('CAP',i,str(e),flush=True);DOC.append(dict(case=i,closed=False,stop=e.args))
 
 with open('FMM-A656-native-eight-near-tight-small-grade-closure.json','x')as f:json.dump(DOC,f,indent=2);f.write('\n')
