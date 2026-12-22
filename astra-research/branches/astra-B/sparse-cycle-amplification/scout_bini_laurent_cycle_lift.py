"""Fixed two-leg extension scout: can a Bini Laurent chart already carry the full cycle?"""
from itertools import product,permutations,combinations
from pathlib import Path
from flint import nmod_mat
from collections import defaultdict,Counter
from random import Random
import numpy as np,re,json,time
p=65521
HERE=Path(__file__).parent
SOURCE=HERE.parent.parent/'astra-A/tmp/apa/bini223-10-52-approx'
def parse(s):
 R={}
 for m in s.strip('()').split('+'):
  z=re.fullmatch(r'(-?)([0-9]*)(x(?:[0-9]+)?i?)?',m);assert z,s
  sign,q,x=z.groups()
  k=int((x or 'x0')[1:].rstrip('i')or '1')*(-1 if x and x.endswith('i')else 1)
  c=int(q or '1')*(-1 if sign else 1)
  if c:R[k]=R.get(k,0)+c
 return {k:c for k,c in R.items() if c}
def load(G):
 D=(2,2,3);sl=[(0,1),(1,2),(0,2)];A=[[]]
 for l in SOURCE.read_text().splitlines():
  if l.startswith('#'):
   if A[-1]:A.append([])
  elif l.strip():A[-1].append([parse(x)for x in l.split()])
 if not A[-1]:A.pop()
 R=[]
 for r in range(10):
  N=[]
  for a,b in sl:
   i,j=G[a],G[b];k=sl.index(tuple(sorted((i,j))))
   N.append([A[k][s*D[j]+t if i<j else t*D[i]+s][r]for s,t in product(range(D[i]),range(D[j]))])
  R.append(N)
 return R
def coefs(T):
 Y=defaultdict(Counter)
 for Z in T:
  U=[[(i,t)for i,t in enumerate(x)if t]for x in Z]
  for (i,u),(j,v),(k,w)in product(*U):
   for (a,x),(b,y),(c,z)in product(u.items(),v.items(),w.items()):Y[a+b+c][i,j,k]+=x*y*z
 return {d:{k:x for k,x in C.items()if x}for d,C in Y.items()if any(C.values())}
def diag(T,free):
 D=[]
 for S in T:
  A,B=[S[i]for i in range(3)if i!=free];X=defaultdict(lambda:np.zeros(len(A)*len(B),dtype=np.int64))
  for i,j in product(range(len(A)),range(len(B))):
   for (e,x),(f,y)in product(A[i].items(),B[j].items()):X[e+f][i*len(B)+j]+=x*y
  D.append(X)
 return D
def limit(D):
 F=[];N=[]
 for W in D:
  X={i:R.copy()%p for i,R in W.items()if np.any(R%p)}
  for t in range(60):
   if not X:break
   e=min(X);X={j-e:R for j,R in X.items()}
   for j,T in F:
    w=X[0][j]
    if not w:continue
    for k,W in T.items():
     X.setdefault(k,np.zeros(len(W),dtype=np.int64));X[k]=(X[k]-w*W)%p
   if np.any(X[0]):
    k=int(np.flatnonzero(X[0])[0]);u=pow(int(X[0][k]),-1,p)
    X={j:R*u%p for j,R in X.items()if np.any(R)}
    F.append((k,X));N.append(t);break
   X.pop(0)
  else:raise RuntimeError('No pivot')
 return np.stack([X[0]for k,X in F]),N
def inverse(A):return np.array(nmod_mat(np.asarray(A,dtype=np.int64).tolist(),p).inv().tolist(),dtype=np.int64)
def target(l):
 M=np.zeros((6,6*6),dtype=np.int64)
 for i in range(3):
  kk=(i,(i+1)%3);J=inverse(l[list(kk)])
  for q in range(2):
   for j,c in enumerate(kk):
    for u in range(2):M[2*c+q,(2*i+q)*6+2*i+u]=J[u,j]
 return M
def gauge(M,G):
 I=inverse(G).T
 X=np.kron(G,np.eye(2,dtype=np.int64));Y=np.kron(I,np.eye(2,dtype=np.int64))
 return (M@np.kron(X,Y).T)%p
def main():
 rr=Random(519);O=[];L=np.array([[1,0],[0,1],[1,1]],dtype=np.int64);TT=target(L)
 for g in ((2,0,1),(2,1,0)):
  D=load(g);C=coefs(D);assert C[0]=={(2*i+q,2*q+j,2*i+j):1 for i,j,q in product(range(3),range(2),range(2))} and min(C)==0
  R,H=limit(diag(D,1));assert len(R)==10
  print('orientation',g,'pivots',H,flush=True)
  A=[];seen=set()
  for a in range(430):
   if a<6:G=np.eye(3,dtype=np.int64)[list(list(permutations(range(3)))[a])]
   else:
    B=np.eye(3,dtype=np.int64)
    for sz in range(rr.randrange(1,7)):
     i,j=rr.sample(range(3),2);B[i]+=rr.choice((-2,-1,1,2))*B[j]
    G=B
   k=tuple(map(int,G.ravel()))
   if k in seen:continue
   seen.add(k)
   W=gauge(R,G);n=nmod_mat(np.vstack((W,TT)).tolist(),p).rank()
   A.append([n,G.tolist()])
  E=Counter(a[0]for a in A);low=min(E)
  print('counts',E,'lowest',low,flush=True)
  O.append(dict(axis=list(g),shape=[3,2,2],min_union=low,histogram=dict(E),gauge_count=len(A),dat=[w for w in A if w[0]==low][:10]))
 (HERE/'BINI-LAURENT-CYCLE-LIFT-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
