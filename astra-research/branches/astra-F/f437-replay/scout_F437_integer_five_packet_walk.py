"""Try genuine integral five-term repairs of the only unresolved two-helper packets."""
from itertools import product,combinations
from fractions import Fraction as Q
from math import gcd,lcm,prod
from pathlib import Path
import json,re,subprocess
p=Path(__file__).parent
repo=p.parent
D=json.loads((repo/'f435-replay/scout_F436_actual_D1069_integer_lifts.json').read_text())[0]
F=[[[Q(v)for v in a]for a in s]for s in D['ambient']]
Z=json.loads((p/'verify_F437_D1069_integer18.json').read_text())
W=Z['slots'][14:]
I0=[i for i in range(17)if D['integral_atoms'][i]]
E={i:s for i,s in zip(I0,Z['slots'][:14])}
base=p/'integer5_packets';base.mkdir(exist_ok=True)
src=(p/'scout_F437_fractional_three_packet.py').read_text()
V=globals().copy();V['__file__']=str(p/'scout_F437_fractional_three_packet.py')
exec(compile(src[src.index('def rr('):src.index('P=[project')],V['__file__'],'exec'),V)
rr=V['rr'];egcd=V['egcd'];inv=V['inv'];mat=V['mul']
def lll_basis(M):
 A=[list(map(int,g))for g in zip(*M)]
 def dot(a,b):return sum(u*v for u,v in zip(a,b))
 def gs():
  S=[];W=[];L=[]
  for a in A:
   U=[dot(a,b)/w for b,w in zip(S,W)]
   b=[Q(v)-sum(c*d for c,d in zip(U,z)) for v,z in zip(a,zip(*S))] if S else list(map(Q,a))
   S.append(b);W.append(dot(b,b));L.append(U)
  return W,L
 W,L=gs();i=1
 while i<len(A):
  for j in range(i-1,-1,-1):
   q=round(L[i][j])
   if q:
    A[i]=[u-q*v for u,v in zip(A[i],A[j])]
    W,L=gs()
  if W[i]>=(Q(3,4)-L[i][i-1]**2)*W[i-1]:i+=1
  else:
   A[i],A[i-1]=A[i-1],A[i];W,L=gs();i=max(1,i-1)
 return list(zip(*A))
def chart(F,a):
 G=[]
 for q in F:
  if rr(G+[q[a]])>len(G):G.append(q[a])
 n=len(G);Y=list(zip(*G))
 I=next(I for I in combinations(range(16),n)if rr([Y[j]for j in I])==n)
 A=mat(Y,inv([Y[j]for j in I]));B=[[int(a==b)for b in range(n)]for a in range(n)]
 for row in A:
  p=mat([row],B)[0];d=lcm(*(x.denominator for x in p))
  if d==1:continue
  p=[int(d*x)for x in p]
  U=[[int(i==j)for j in range(n)]for i in range(n)]
  for i in range(1,n):
   x,y=p[0],p[i]
   if not y:continue
   g,s,t=egcd(x,y)
   for c in U:c[0],c[i]=s*c[0]+t*c[i],-(y//g)*c[0]+(x//g)*c[i]
   p[0]=g;p[i]=0
  for c in U:c[0]*=d//gcd(d,p[0])
  B=mat(B,U)
 H=lll_basis(mat(A,B))
 assert all(type(u) is int for h in H for u in h)
 D=inv([H[j]for j in I])
 P=[[sum(u*v for u,v in zip(c,[t[a][j]for j in I]))for c in D]for t in F]
 assert all(u.denominator==1 for t in P for u in t)
 P=[[int(u)for u in t]for t in P]
 assert all([sum(u*v for u,v in zip(a0,t))for a0 in H]==t0[a]for t,t0 in zip(P,F))
 return H,P
J=[(1,7),(1,9),(7,9)]
for h,o in enumerate(J):
 A=W+[E[i]for i in o]
 M=[chart(A,a)for a in range(3)]
 dims=[len(u[0])for u,v in M];n=max(dims)
 Z0=[tuple(list(t[a])+[0]*(n-dims[a])for a in range(3))for t in zip(*(V for U,V in M))]
 q=max(abs(v)for s in Z0 for a in s for v in a)
 src=f'{n} 6\n'+''.join(' '.join(str(v)for leg in s for v in leg)+'\n'for s in Z0)
 (base/f'packet{h}.in').write_text(src)
 print(h,o,dims,q,'begin',flush=True)
 for cap in (max(q,2),max(q,4),max(q,8)):
  res=subprocess.run([repo/'rank48-public'/'residual_integer_flip_walk.run','1000000',str(cap),'2','12000',str(4400+4*h+cap)],input=src,text=True,capture_output=True,check=True)
  (base/f'packet{h}_cap{cap}.log').write_text(res.stdout)
  B=res.stdout.strip().splitlines();i=max(i for i,s in enumerate(B)if s.startswith('verified integer rank'))
  r=int(B[i].split()[3]);print(h,cap,r,B[i],flush=True)
  if r<6:
   Q0=[]
   for line in B[i+1:i+1+r]:
    w,*Z=line.split('|');w=int(w)
    Q0.append([list(map(int,z.split()))for z in Z]);Q0[-1][0]=[u*w for u in Q0[-1][0]]
   W0=[[[sum(c*d for c,d in zip(row,t[a]))for row in M[a][0]]for a in range(3)]for t in Q0]
   assert [sum(prod(s[a][t[a]]for a in range(3))for s in W0)for t in product(range(16),repeat=3)]==[sum(prod(s[a][t[a]]for a in range(3))for s in A)for t in product(range(16),repeat=3)]
   (base/'integer17_hit.json').write_text(json.dumps(dict(helpers=o,repaired=W0),indent=2)+'\n')
   exit()
