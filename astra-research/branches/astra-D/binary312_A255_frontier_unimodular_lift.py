"""Exact bounded coefficient replay of mixed formal F2 fixed-W bases (no sign SAT)."""
from pathlib import Path
from itertools import product
from collections import defaultdict,Counter
from argparse import ArgumentParser
import json
import sympy as sp
from binary312_trade_census import exact,target
from binary312_pair_dep import Quotient
from binary312_patch_relations import outer
from verify_tensor import read,check

def mask(x):return sum((int(c)&1)<<i for i,c in enumerate(x))
def xyz(z):return tuple(mask(t)for t in z)

def align(T,S):
 G=defaultdict(list);K=set(S)-set(T)
 J=[i for i,t in enumerate(T)if t not in set(S)]
 for i in J:G[T[i][2]].append(i)
 M={}
 for t in sorted(K):M[G[t[2]].pop()]=t
 assert set(M)==set(J)
 return sorted(J),[M[i]for i in J]

def frame(A,Q,I,j):
 k=1-j;U,W=[A['uvw'[p]]for p in (j,2)];B=[U[i]for i in I];Z=[W[i]for i in I];n=len(I)
 base=[outer(mask(B[z]),mask(Z[z]),63)for z in range(n)]
 E=Quotient(base);H=[]
 for t,p in enumerate(I):
   w=Z[t];g=next(i for i,c in enumerate(w)if c);assert w[g]in (-1,1)
   V=[tuple(c*W0[g]*w[g]for c in u)for u,W0 in zip(B,Z,strict=True)]
   R=set()
   for b0,w0 in product(range(len(B[0])),range(63)):
      v0=tuple(B[j0][b0]*Z[j0][w0]-V[j0][b0]*w[w0]for j0 in range(n))
      if any(v0):R.add(v0)
   H.append((V,sorted(R,key=lambda q:(sum(bool(c)for c in q),q))))
 return E,H

def runs(A,T,C,I,j,L,opt):
 V,U=frame(A,T,I,j);src=[A['uvw'[1-j]][i]for i in I];out=[];J=[]
 for ix,new in enumerate(L):
   expected=new[j];z,w=V.reduce(outer(expected,new[2],63))
   if z:return dict(failure='span',axis=j)
   P,Q=U[ix];K=[]
   choices=[tuple(c for c in range(-opt.coeff,opt.coeff+1) if c%2==((w>>i)&1)) for i in range(len(I))]
   for v in product(*choices):
      if next((c for c in v if c),0)<0:continue
      if any(sum(a*b for a,b in zip(v,q))for q in Q):continue
      u=tuple(sum(v[i]*q for i,q in enumerate(col))for col in zip(*P))
      if mask(u)==expected:K.append((v,u))
   if not K:return dict(failure='integral domain',axis=j,slot=I[ix])
   K.sort(key=lambda t:(max(map(abs,t[1])),sum(abs(x)>1 for x in t[1]),sum(abs(x)for x in t[0]),t))
   J.append(K[:opt.capdom])
 Z=None;J0=0
 for B in product(*J):
    J0+=1
    if J0>opt.capcomb:break
    K=sp.Matrix.hstack(*(sp.Matrix(v)for v,x in B))
    det=int(K.det());assert det%2
    P=sp.Matrix(src).T*K.inv().T
    if any(v.q!=1 for v in P):continue
    D=[[int(z)for z in row]for row in P.T.tolist()]
    if any(mask(u)!=v[1-j]for u,v in zip(D,L,strict=True)):continue
    E1=[list(x)for v,x in B]
    coeff=[x for q in E1+D for x in q];obj=max(map(abs,coeff)),sum(abs(x)>1 for x in coeff),sum(bool(x)for x in coeff)
    if Z is None or obj<Z[0]:Z=(obj,det,D,E1,K)
 if Z is None:return dict(failure='dual integral',axis=j,domains=list(map(len,J)),tested=J0)
 obj,det,D,E1,K=Z;Y={k:[list(t)for t in A[k]]for k in 'uvw'};Y.update(n=A['n'],m=A['m'])
 for p,i in enumerate(I):Y['uvw'[j]][i]=E1[p];Y['uvw'[1-j]][i]=D[p]
 binary=[xyz(z)for z in zip(*(Y[k]for k in 'uvw'),strict=True)];assert set(binary)==set(C)
 idx=opt.out.stem+'_lift'+str(opt.trial)+'_'+str(j)+'.json';P=Path(idx)
 P.write_text(json.dumps(Y,separators=(',',':'))+'\n')
 shape,terms,_,_,sha=read(P);v=check(shape,terms,'ZT'if obj[0]==1 else 'Z')
 assert v['violations']==0 and v['active_products']==313
 return dict(sha=sha,exact=v,axis=j,det=det,obj=obj,artifact=idx,changed=I,matrix=[[int(x)for x in v]for v in K.tolist()])

def run(opt):
 A=json.loads(opt.base.read_text())
 T=[xyz(z)for z in zip(*(A[k]for k in 'uvw'),strict=True)];assert exact(T)==target
 Q=json.loads(opt.source.read_text());Z=[]
 for i,s in enumerate(Q[:opt.n]):
   opt.trial=i
   C=[tuple(t)for t in s['scheme']];assert exact(C)==target
   I,L=align(T,C);print('trying',i,s['cost'],I,flush=True)
   U=[runs(A,T,C,I,j,L,opt)for j in (0,1)]
   out=dict(trial=i,cost=s['cost'],slots=I,results=U);Z.append(out)
   print({k:v for k,v in out.items()},flush=True)
   opt.out.write_text(json.dumps(Z,indent=2)+'\n')
if __name__=='__main__':
 P=ArgumentParser();P.add_argument('source',type=Path);P.add_argument('out',type=Path);P.add_argument('--base',type=Path,default=Path('../astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json'));P.add_argument('--n',type=int,default=10);P.add_argument('--coeff',type=int,default=2);P.add_argument('--capdom',type=int,default=5);P.add_argument('--capcomb',type=int,default=4000);run(P.parse_args())
