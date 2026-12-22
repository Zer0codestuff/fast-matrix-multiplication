"""Independently verify physical rank-two of every eigenchannel factor on the generic six-cover."""
from pathlib import Path
from itertools import product,combinations,permutations
from hashlib import sha256
import json
p=Path(__file__).parent
P=p/'verify_F507_checkerboard_full_six.py'
Z=globals().copy();Z['__file__']=str(P);exec(compile(P.read_text().split('Z=[]\nfor a,i')[0],str(P),'exec'),Z)
A=Z['A'];O=Z['O'];OF=Z['OF'];G=Z['G'];F=Z['F'];B0=Z['B0'];H=Z['H'];J=G['IX'];zero=H['zero'];one=H['one']
def matmul(A,B):return Z['pmm'](A,B)
N=[]
for a in range(3):
 S=O[:];S[(a+2)%3]=OF[(a+2)%3]
 FL=Z['target']([J[k]for i in range(16)for k in G['fidx'][a][i]],S)
 X=Z['arr']([F(q)for q in FL],8);C=Z['inv']([X[i]for i in G['axes'][a]])
 L=Z['mm'](X,C)
 if a<2:L=Z['mm'](L,Z['inv']([[F(v)for v in r]for r in Z['B'][a]]))
 vals,_=Z['clear']([q for r in L for q in r])
 N.append(Z['arr'](Z['reduce_polys'](vals),8))
 print('native inverse frame',a,'max degree',max(q.total_degree()for q in vals),flush=True)
def adj(C):return [[C[1][1],-C[0][1]],[-C[1][0],C[0][0]]]
def lift(Q):
 I,J,C,d=Z['choose'](Q)
 return I,matmul([[r[j]for j in J]for r in Q],adj(C))
def d2(A):return A[0][0]*A[1][1]-A[0][1]*A[1][0]
def lin(A,B):
 X=[]
 for u in A:
  X.append(tuple(sum((r*c[k]for r,c in zip(u,B)if r and c[k]),zero)for k in range(2)))
 return X
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def inz(a):return any(a)
def mkm(tau,delta):
 def mul(a,b):
  t=a[1]*b[1]
  return a[0]*b[0]-t*delta,a[0]*b[1]+a[1]*b[0]+t*tau
 return mul
def test(A,mul):
 A=Z['arr'](Z['reduce_polys']([q for r in A for q in r]),2)
 ss=list(combinations(range(4),2));IJ=list(product(range(4),repeat=2))
 def minor(p,q):
  return sub(mul(A[4*p[0]+q[0]],A[4*p[1]+q[1]]),mul(A[4*p[0]+q[1]],A[4*p[1]+q[0]]))
 p,q=next((x,y)for x,y in product(ss,repeat=2)if inz(minor(x,y)))
 a,b,c,d=A[4*p[0]+q[0]],A[4*p[0]+q[1]],A[4*p[1]+q[0]],A[4*p[1]+q[1]]
 dt=minor(p,q)
 checks=0
 for i,j in IJ:
  if i in p or j in q:continue
  x,y=A[4*i+q[0]],A[4*i+q[1]]
  vv,ww=A[4*p[0]+j],A[4*p[1]+j]
  s=sub(mul(x,d),mul(y,c));t=sub(mul(y,a),mul(x,b))
  assert not inz(sub(mul(dt,A[4*i+j]),add(mul(s,vv),mul(t,ww)))),(p,q,i,j)
  checks+=1
 return checks,(p,q)
X0=[]
for a,i in product(range(2),range(4)):
 I=[2*j+k for j,k in product(range(4),range(2))if(i+j)%2==1-a]
 if a==0:L=[A[k][2*i+s][j]for s,j,k in product(range(2),I,range(8))]
 else:L=[A[k][j][2*i+s]for s,j,k in product(range(2),I,range(8))]
 L=Z['reduce_polys'](L);S=[[[L[32*i+8*j+k]for k in range(8)]for j in range(4)]for i in range(2)]
 Q1=[[S[i][j][k]for i,k in product(range(2),range(8))]for j in range(4)]
 Q2=[[S[i][j][k]for i,j in product(range(2),range(4))]for k in range(8)]
 J,L1=lift(Q1);K,L2=lift(Q2)
 M0,M1=[[[S[i][j][k]for j in J]for i in range(2)]for k in K]
 C=[[1,0],[0,1]]
 if not d2(M0)(*B0):M0=[[v+w for v,w in zip(x,y)]for x,y in zip(M0,M1)];C[1]=[-1,1]
 if not d2(M0)(*B0):M0,M1=M1,M0;C=C[::-1]
 d=d2(M0);assert d(*B0)
 A0=matmul(M1,adj(M0))
 shift=A0[0][0]
 common=A0[0][1].gcd(A0[1][0]).gcd(A0[1][1]-shift)
 assert common
 A0=[[zero,A0[0][1]//common],[A0[1][0]//common,(A0[1][1]-shift)//common]]
 tau=A0[1][1];delta=d2(A0);mul=mkm(tau,delta)
 assert tau*tau-4*delta
 Va=[(-tau,one),(A0[1][0],zero)]
 Vb=lin(Z['trans'](M0),[(-tau,one),(A0[0][1],zero)])
 Vc=[(d*u+shift*v,v*common)for u,v in zip(*C)]
 def reduce_pair(L):return Z['arr'](Z['reduce_polys']([q for r in L for q in r]),2)
 Va,Vb,Vc=map(reduce_pair,(Va,Vb,Vc))
 print('strip',a,i,'char degrees',tau.total_degree(),delta.total_degree(),'scalar group',common.total_degree(),'pencil depth',max(q.total_degree()for v in Va+Vb+Vc for q in v),flush=True)
 P0=[[w[2*i],w[2*i+1]]for w in N[a]]
 P1=matmul([[w[j]for j in I]for w in N[1-a]],L1)
 P2=matmul(N[2],L2)
 W=[lin(r,v)for r,v in zip([P0,P1,P2],[Va,Vb,Vc])]
 V=[]
 for axis,w in enumerate(W):
  print("physical factor check",a,i,axis,flush=True)
  V.append(test(w,mul))
 print('strip',a,i,'both Galois roots physical rank 2; 3×3 Schur checks',sum(v[0]for v in V),flush=True)
 X0.append(dict(side=a,i=i,physical_pivots=[v[1]for v in V],exact_minors=sum(v[0]for v in V)))
P=p/'verify_F517_native_rank_two_reduced_eigenvalue.json'
P.write_text(json.dumps(X0,indent=2)+'\n');print(sha256(P.read_bytes()).hexdigest())
