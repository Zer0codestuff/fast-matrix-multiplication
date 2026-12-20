"""Finite-field reconnaissance (not a characteristic-zero certificate) for C734/C735."""
from itertools import product
import argparse,json
from pathlib import Path
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--primes',default='7,13,19,31,37');a=P.parse_args();R=[]

def matinv(M,p):
 A=[[z%p for z in v]+[int(i==j) for j in range(len(M))] for i,v in enumerate(M)];d=len(M)
 for i in range(d):
  j=next((k for k in range(i,d) if A[k][i]),None)
  if j is None:return None
  A[i],A[j]=A[j],A[i];v=pow(A[i][i],-1,p);A[i]=[(q*v)%p for q in A[i]]
  for k in range(d):
   if k==i:continue
   v=A[k][i];A[k]=[(x-v*y)%p for x,y in zip(A[k],A[i])]
 return [v[d:] for v in A]

def mul(M,v,p):return [sum(a*b for a,b in zip(w,v))%p for w in M]
def trans(M):return list(zip(*M))
def cv(v,w,sg,p):
 # Sums of products with weight of cubic factors already separated.
 return [(sum(w[i]*w[(i+sg)%3]*v[i][j]*v[(i+sg)%3][k] for i in range(3))-int(j==0 and k==2)*sum(w[i]*w[(i+sg)%3]*v[i][2]*v[(i+sg)%3][0] for i in range(3)))%p for j,k in [(1,1),(1,2),(2,1),(0,2)]]

def det(M):
 return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])

def prod(u):
 x=1
 for q in u:x*=q
 return x

for p in map(int,a.primes.split(',')):
 for rel in (1,-1):
  sizes=[0,0,0,0,0,0];ex=[]
  for pp,q in product(range(2,p),repeat=2):
   if pp==q:continue
   if rel==1 and (pp*pp+q*q+1-pp*q-pp-q)%p:continue
   bb=(1,pp*pow(q,-1,p)%p,pp);aa=(1,pp,q);F=[(1,aa[i],bb[i]) for i in range(3)];G=[(1,aa[i],bb[(i+1)%3]) for i in range(3)];gi=matinv(trans(G),p);fi=matinv(trans(F),p)
   if gi is None or fi is None:continue
   sizes[0]+=1
   H=[mul(gi,[-v for v in w],p) for w in F];H=trans(H)
   for s2,s3 in product(range(1,p),repeat=2):
    s=(1,s2,s3);t=mul(H,s,p)
    if not all(t):continue
    A=cv(F,s,1,p);B=cv(G,t,rel,p)
    if any(A[i] and not B[i] for i in range(4)):continue
    X=next((i for i in range(4) if B[i]),None);LL=range(1,p) if X is None else [(-A[X]*pow(B[X],-1,p))%p]
    for lam in LL:
     if lam in (0,p-1) or any((a+lam*b)%p for a,b in zip(A,B)):continue
     sizes[1]+=1
     if (s2*s3+lam*lam*t[0]*t[1]*t[2])%p:continue
     sizes[2]+=1
     # Require nonzero Ω XY, which is an essential premise in C733.
     def skew(v,w,sg):return sum(w[i]*w[(i+sg)%3]*(v[i][0]*v[(i+sg)%3][1]-v[i][1]*v[(i+sg)%3][0]) for i in range(3))
     if (skew(F,s,1)+lam*skew(G,t,rel))%p==0:continue
     sizes[3]+=1
     gf=2*lam*pow(1+lam,-1,p)%p;coef=gf*pow(3,-1,p)%p
     tau=coef*(prod(s)*det(F)+rel*lam*prod(t)*det(G))%p
     K=gf*prod(s)*(pp-1)*(pp-q)*(q-1)*pow(q,-1,p)%p
     def he(i,j):return coef*(sum(s[h]*s[(h+1)%3]*F[h][i]*F[(h+1)%3][j] for h in range(3))+lam*sum(t[h]*t[(h+rel)%3]*G[h][i]*G[(h+rel)%3][j] for h in range(3)))%p
     v=he(0,1);w=he(1,0);d=(v-w)%p
     assert d
     if (3*d*tau-K*(v+w))%p:continue
     sizes[4]+=1
     if (2*K*K-9*d*d*he(2,2))%p:continue
     sizes[5]+=1
     if len(ex)<4:ex.append(dict(pvar=pp,qvar=q,lam=lam,s=s,T=t))
  R.append(dict(prime=p,relative=rel,counts=sizes,examples=ex));print(p,rel,sizes,ex,flush=True)
  Path(a.out).write_text(json.dumps(R,indent=2))
