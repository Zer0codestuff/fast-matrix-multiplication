#!/usr/bin/env python3
"""Double-quotient lifting barrier for actual polynomial-kernel 6³ dissection."""
from pathlib import Path
from itertools import product
import json
import sympy as S
from fmm_a2196_core17_kernel_syzygy_margins import data
from fmm_a1992_KW_rank153_F2_mod4_audit import rank

def tensor(F):
 W={}
 for t in F:
  for u,v,w in product(*[[(i,x)for i,x in enumerate(z)if x]for z in t]):
    k=(u[0],v[0],w[0]);W[k]=W.get(k,0)+u[1]*v[1]*w[1]
 return {k:x for k,x in W.items()if x}

def axs(T,h):
 D={}
 for J,v in T.items():
    i=J[h];k=J[:h]+J[h+1:];D.setdefault(i,{})[k]=v
 return D

def main():
 p,A,L,R=data();T=tensor(A)
 C=S.zeros(5,12);U=S.zeros(4,12)
 for j,i in enumerate((0,1,2,3,11)):C[j,i]=1
 for j,i in enumerate((4,6,8,11)):U[j,i]=1
 U[1,7]=-1
 Ar=axs(tensor([(u,v,C*S.Matrix(w))for u,v,w in A]),0)
 Cl=axs(tensor([(U*S.Matrix(u),v,w)for u,v,w in A]),2)
 assert not tensor([(U*S.Matrix(u),v,C*S.Matrix(w))for u,v,w in A])
 # Column spans from the transposed flattening.
 def subspace(d,h):
   idx=sorted({k for v in d.values()for k in v});return S.Matrix(12,len(idx),lambda i,j:d.get(i,{}).get(idx[j],0))
 X=subspace(Ar,0);Y=subspace(Cl,2)
 Q1=S.Matrix.vstack(*(v.T for v in X.T.nullspace()));Q2=S.Matrix.vstack(*(v.T for v in Y.T.nullspace()))
 def cone(F,tag):
   A0=tensor(F);z=axs(A0,1);cols=sorted({k for v in z.values()for k in v})
   D=[];basis=[]
   for i,x in sorted(z.items()):
      u=[x.get(k,0)for k in cols]
      if S.Matrix(D+[u]).rank()>len(D):D.append(u);basis.append(i)
   q=S.symbols('q0:'+str(len(D)));V=S.zeros(max(k[0]for k in cols)+1,max(k[1]for k in cols)+1)
   for ij,Z in zip(cols,zip(*D)):V[ij]=sum(a*b for a,b in zip(q,Z))
   nonzero=[(i,j,str(V[i,j]))for i in range(V.rows)for j in range(V.cols)if V[i,j]]
   I=set()
   for i in range(V.rows):
    for j in range(i+1,V.rows):
     for k in range(V.cols):
      for l in range(k+1,V.cols):
       v=S.expand(V[i,k]*V[j,l]-V[i,l]*V[j,k])
       if v:I.add(v)
   G0=S.groebner(list(I),*q,domain=S.QQ);G2=S.groebner(list(I),*q,modulus=2)
   R=dict(basis=basis,rows=nonzero,grob_Q=[str(v)for v in G0],grob_F2=[str(v)for v in G2])
   print(tag,R,flush=True)
   return R
 print('true projection marginals',X.rank(),Y.rank(),'quotient dimensions',Q1.rows,Q2.rows,flush=True)
 large=[(Q1*S.Matrix(u),v,Q2*S.Matrix(w))for u,v,w in A]
 W=tensor(large);I=[i for i,t in enumerate(large)if all(any(B)for B in t)]
 out=dict(R_Upole=list(map(list,X.columnspace())),L_Wpole=list(map(list,Y.columnspace())),double_staying=I,rank={});print('survivors',I,flush=True)
 for h in range(3):
    K=axs(W,h);J=sorted({k for v in K.values()for k in v});M=S.Matrix([[v.get(z,0)for z in J]for _,v in sorted(K.items())]);r=M.rank()
    k=rank(sum((int(w)&1)<<i for i,w in enumerate(r))for r in M.tolist());out['rank'][h]={'Q':r,'F2':k};print(h,r,k,flush=True)
 
 out['cone_R']=cone([(u,v,C*S.Matrix(w))for u,v,w in A],'R')
 out['cone_L']=cone([(U*S.Matrix(u),v,w)for u,v,w in A],'L')
 out['cone_D']=cone(large,'double')
 out['R_visible']=[i for i,(u,v,w) in enumerate(A)if any(C*S.Matrix(w))]
 out['L_visible']=[i for i,(u,v,w) in enumerate(A)if any(U*S.Matrix(u))]
 out['R_paired_B_dims']=S.Matrix([list(A[i][1])for i in out['R_visible']]).rank()
 out['L_paired_B_dims']=S.Matrix([list(A[i][1])for i in out['L_visible']]).rank()
 Path('FMM-A2198-core17-kernel-dissect-double-quotient-result.json').write_text(json.dumps(out,default=str,indent=2)+'\n')
 print(out,flush=True)
if __name__=='__main__':main()
