"""Binary C4-symmetric MM: exact transfer images for every physical Jordan action."""
from itertools import product, permutations
from collections import Counter
import json
from pathlib import Path
DS=(8,10,20)
def bits(w):
 while w:
  x=w&-w;yield x.bit_length()-1;w^=x
def app(X,w):
 y=0
 for i in bits(w):y^=X[i]
 return y
def cols_id(n):return [1<<i for i in range(n)]
def compose(X,Y):return [app(X,w)for w in Y]
def transpose(X,n):return [sum(((w>>i)&1)<<j for j,w in enumerate(X))for i in range(n)]
def add(X,Y):return [x^y for x,y in zip(X,Y)]
def jordan(la):
 X=cols_id(sum(la));k=0
 for i in la:
  for j in range(1,i):X[k+j]^=1<<(k+j-1)
  k+=i
 return X
def invariants(X):
 E={};N=[]
 for i,w in enumerate(X):
  y=1<<i
  while w:
   j=w.bit_length()-1
   if j not in E:E[j]=(w,y);break
   a,b=E[j];w^=a;y^=b
  if not w:N.append(y)
 return N
def inv_order4(X):return compose(compose(X,X),X)
def kron_ab(X,Y):
 a,b=len(X),len(Y)
 return [sum(X[i]<<(a*j)for j in bits(Y[k]))for k in range(b)for i in range(a)]
def axes(X,Y,Z):
 # U index 2*i+k, V index 5*k+j, W index 4*j+i.
 return (kron_ab(transpose(inv_order4(Y),len(Y)),X),
         kron_ab(transpose(inv_order4(Z),len(Z)),Y),
         kron_ab(transpose(inv_order4(X),len(X)),Z))
def pure(a,b,c):
 e=sum(b<<(10*i)for i in bits(a))
 return sum(c<<(20*i)for i in bits(e))
T=sum(1<<(((2*i+k)*10+(5*k+j))*20+4*j+i)for i,k,j in product(range(4),range(2),range(5)))
def algebra(X):
 L={}
 def insert(x):
  while x:
   i=x.bit_length()-1
   if i in L:x^=L[i]
   else:L[i]=x;return
 for w in X:insert(w)
 return L,insert
def rem(x,L):
 while x:
  i=x.bit_length()-1
  if i not in L:return False
  x^=L[i]
 return True
def part(n,m=None):
 if n==0:yield ();return
 if m is None:m=min(n,4)
 for i in range(min(n,m),0,-1):
  for P in part(n-i,i):yield (i,)+P
def flat(X,dims):
 Y=[{} for _ in range(3)]
 for a,b,c in X:
  for l in range(3):
   i,j=[x for x in range(3)if x!=l]
   p=(a,b,c)
   Y[l][p[l]]=Y[l].get(p[l],0)^(1<<(dims[j]*p[i]+p[j]))
 return [len(algebra(M.values())[0])for M in Y]
def test_restriction(L):
 # L consists of lists of covectors in each leg.
 tr=[transpose(X,DS[k])for k,X in enumerate(L)]
 X=Counter()
 for i,j,k in product(range(4),range(5),range(2)):
  for a,b,c in product(bits(tr[0][2*i+k]),bits(tr[1][5*k+j]),bits(tr[2][4*j+i])):X[a,b,c]^=1
 return flat((p for p,v in X.items()if v),list(map(len,L)))
if __name__=='__main__':
 out=[]
 for Ps in product(part(4),part(2),part(5)):
  if max(map(max,Ps))<3:continue
  G=axes(*[jordan(z)for z in Ps]);Sq=[compose(X,X)for X in G];Cube=[compose(X,Y)for X,Y in zip(G,Sq)]
  assert [compose(X,Y)for X,Y in zip(G,Cube)]==[cols_id(d)for d in DS]
  tg=0
  for i,k,j in product(range(4),range(2),range(5)):tg^=pure(G[0][2*i+k],G[1][5*k+j],G[2][4*j+i])
  assert tg==T
  K1=[invariants(add(X,cols_id(d)))for X,d in zip(G,DS)]
  K2=[invariants(add(X,cols_id(d)))for X,d in zip(Sq,DS)]
  R1=[invariants(add(transpose(X,d),cols_id(d)))for X,d in zip(G,DS)]
  R2=[invariants(add(transpose(X,d),cols_id(d)))for X,d in zip(Sq,DS)]
  base1,add1=algebra(pure(*x)for x in product(*K1))
  base2,add2=algebra(pure(*v)^pure(*[app(W,x)for W,x in zip(G,v)])for v in product(*K2))
  base4,add4=algebra(pure(1<<i,1<<j,1<<k)^pure(G[0][i],G[1][j],G[2][k])^pure(Sq[0][i],Sq[1][j],Sq[2][k])^pure(Cube[0][i],Cube[1][j],Cube[2][k])
                     for i,j,k in product(*[range(d)for d in DS]))
  B=[base1,base2,base4]
  spans={}
  dims={}
  for S in range(1,8):
   E=algebra(w for j,M in enumerate(B)if S>>j&1 for w in M.values())[0]
   spans[S]=rem(T,E);dims[S]=len(E)
  Z=dict(partitions=Ps,span_T_membership=spans,span_dims=dims,fix_dims_1=list(map(len,K1)),fix_dims_2=list(map(len,K2)),
         singleton_min=max(test_restriction(R1)),short_orbit_short_terms_min=max(test_restriction(R2)))
  out.append(Z)
  print(Ps,spans,Z['singleton_min'],Z['short_orbit_short_terms_min'],flush=True)
 Path('binary425-D240-C4-invariant-linear-obstruction.json').write_text(json.dumps(out,indent=2)+'\n')
 print('Summary',len(out),Counter((x['span_T_membership'][4],x['span_T_membership'][7])for x in out),flush=True)
