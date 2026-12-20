"""Exact rational fixed-pair dictionary cover with primitive hyperplane auditing."""
import argparse,collections,itertools,json,time
from pathlib import Path
from fractions import Fraction as Q
import flint
p=argparse.ArgumentParser();p.add_argument('axis',type=int);p.add_argument('--seconds',type=int,default=60);p.add_argument('--flags',type=int,default=280000);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));F=json.load(open(f'FMM-A860-raw-span-two-adic-lifts-free{a.axis}.json'))
D=[49,63,63];n=313;i,j=[k for k in range(3)if k!=a.axis]
T=list(zip(*(list(map(tuple,O[k]))for k in 'uvw')))
A=[(T[k][i],T[k][j],tuple(int(k==l)for l in range(n)))for k in range(n)]
A+=[(tuple(v['u']),tuple(v['v']),tuple(Q(x)for x in v['coords']))for v in F['exact']]
P=list(range(n))
def root(i):
 while P[i]!=i:P[i]=P[P[i]];i=P[i]
 return i
def supp(x):return [i for i,v in enumerate(x)if v]
for x,y,c in A:
 Z=supp(c)
 for i0 in Z[1:]:P[root(i0)]=root(Z[0])
G=collections.defaultdict(list)
for i0 in range(n):G[root(i0)].append(i0)
comp=collections.defaultdict(list)
for k,(x,y,c)in enumerate(A):
 J=supp(c);assert all(root(j0)==root(J[0])for j0 in J)
 comp[root(J[0])].append(k)
def brank(V):
 B={}
 for v in V:
  while v:
   z=v.bit_length()-1
   if z not in B:B[z]=v;break
   v^=B[z]
 return len(B)
def matrix_rank_rows(V):
 if not V:return 0
 if all(isinstance(x,int)or x.denominator==1 for v in V for x in v):return flint.fmpz_mat([[int(x)for x in v]for v in V]).rank()
 return flint.fmpq_mat([[str(x)for x in v]for v in V]).rank()
def rem(W,B):
 X=list(W)
 for k,v in B:
  if X[k]:
   c=Q(X[k]);X=[a-c*b for a,b in zip(X,v)]
 return tuple(X)
def linear(B,x):
 x=rem(x,B)
 j=next((k for k,u in enumerate(x)if u),None)
 if j is None:return B
 z=x[j];v=tuple(Q(u)/z for u in x)
 return tuple(sorted([(k,rem(w,[(j,v)]))for k,w in B]+[(j,v)]))
def shrink(x):return tuple(Q(y)/next(v for v in x if v) for y in x)if any(x)else x
def basis(V):
 B=()
 for v in V:B=linear(B,v)
 return B
def verify(S):
 c=collections.Counter()
 for T0 in S:
  if not any(T0[0])or not any(T0[1])or not any(T0[2]):continue
  for (i,u),(j,x),(k,y) in itertools.product(*[[(i,v)for i,v in enumerate(q)if v]for q in T0]):c[i,j,k]+=u*x*y
 assert {k:v for k,v in c.items()if v}=={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
out=[];t0=time.monotonic();found=None;flags=0
for k0,H in sorted(G.items(),key=lambda z:(len(z[1]),z[1])):
 if len(H)==1:continue
 if time.monotonic()-t0>=a.seconds:break
 N=len(H);R=[(g,tuple(A[g][2][i0]for i0 in H))for g in comp[k0]]
 Y=[tuple(T[l][a.axis][r]for l in H)for r in range(D[a.axis])]
 B=basis(Y);d0=len(B);q=N-1-d0
 if q<0:out.append(dict(anchors=H,status='full_target_rank'));continue
 Q0=collections.defaultdict(list)
 for g,v in R:Q0[shrink(rem(v,B))].append((g,v))
 zg=tuple(0 for v in H);W=[x for x in Q0 if any(x)];s0=matrix_rank_rows([v for g,v in Q0.get(zg,[])])
 seen=set();local=0;best=s0;complete=True;witness=None
 def tr(C):
  global seen,local,best,complete,witness,flags
  if time.monotonic()-t0>=a.seconds or flags>=a.flags:complete=False;return
  if C in seen:return
  seen.add(C);local+=1;flags+=1
  P0=[(g,v)for k,L in Q0.items()if not any(rem(k,C))for g,v in L]
  if len(P0)>=d0+len(C):
   r0=matrix_rank_rows([v for g,v in P0]);best=max(best,r0-len(C))
   if r0==d0+len(C):witness=P0;return
  if len(C)==q:return
  for x in W:
   U=linear(C,x)
   if len(U)>len(C):tr(U)
   if witness is not None or not complete:return
 tr(())
 print(a.axis,H,'target',d0,'nullity',q+1,'atoms',len(R),'quotient classes',len(W),'zero',s0,'flags',local,
      'best',best,'complete',complete,'promising',witness is not None,flush=True)
 if witness is not None:
  X=[];S=[]
  for g,v in witness:
   U=basis(S+[v])
   if len(U)>len(S):S.append(v);X.append(g)
  assert len(S)<=N-1
  B0=flint.fmpq_mat([[str(v[j])for j,_ in basis(S)]for v in S]).transpose()
  Y0=flint.fmpq_mat([[str(v[j])for v in Y]for j,_ in basis(S)])
  Z=B0.solve(Y0)
  V=[[Q(str(Z[i0,j0]))for j0 in range(Z.ncols())]for i0 in range(Z.nrows())]
  S0=[T[k]for k in range(n)if k not in H]
  for k,v in zip(X,V):
   q0=[None]*3;q0[i]=A[k][0];q0[j]=A[k][1];q0[a.axis]=tuple(v)
   if any(v):S0.append(tuple(q0))
  assert len(S0)<=312;verify(S0)
  found=f'FMM-A861-779-exact-Q-rank{len(S0)}-free{a.axis}.json'
  with open(found,'x')as file:
   json.dump(dict(n=O['n'],m=len(S0),**{s:[[str(x)for x in v]for v in Q0]for s,Q0 in zip('uvw',zip(*S0))}),file,separators=(',',':'));file.write('\n')
 out.append(dict(anchors=H,atoms=len(R),target=d0,flags=local,complete=complete,best=best,found=found))
 if found or not complete:break
with open(f'FMM-A861-rational-raw-span-cover-free{a.axis}.json','x')as f:
 json.dump(dict(axis=a.axis,examined=out,flags=flags,full_witness=found),f,indent=2);f.write('\n')
print('TOTAL',a.axis,'flags',flags,'components',len(out),'exact witness',found,flush=True)
