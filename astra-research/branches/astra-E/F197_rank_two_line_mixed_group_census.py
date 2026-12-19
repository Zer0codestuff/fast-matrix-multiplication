"""Finite-field obstruction to straight lines with few groupwise mixed updates."""
from itertools import product
from collections import Counter
import json,time,sys
from pathlib import Path
from math import lcm
from flint import fmpq_mat,nmod_mat
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F40_cross_group_rank_substitution import cols,rows,rankfactor,null,sha
from F196_groupwise_row_column_exact_lines import terms_chart,exact_columns
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def convert(A,p):
    d=lcm(*(int(w.denominator)for w in A.entries()))
    v=[int(w*d)%p for w in A.entries()]
    return nmod_mat(A.nrows(),A.ncols(),v,p)

def null0(M,p):
    X,r=M.rref();n=M.ncols();piv=[next(i for i in range(n)if X[j,i])for j in range(r)];C=[i for i in range(n)if i not in piv]
    Z=nmod_mat(n,len(C),p)
    for h,j in enumerate(C):
       Z[j,h]=1
       for i,k in enumerate(piv):Z[k,h]=(-int(X[i,j]))%p
    return Z,r
def cols0(M,J,p):
    return nmod_mat(M.nrows(),len(J),[M[i,j]for i in range(M.nrows())for j in J],p)
def search(A,sz,d,max_budget,p,cap):
  E=nmod_mat(d,d,[int(i==j)for i in range(d)for j in range(d)],p);seen=set();C=Counter();leaf=[]
  def dfs(X,mask,budget,sel):
     if C['nodes']>=cap or leaf:return
     # Choose a group that most shrinks the two unskipped branches. A skip is only
     # allowed for a non-singleton group. If a side is already fitted, skip is redundant.
     k=None;score=-1;threshold=-1;choice=[]
     for i,AB in enumerate(A):
        if not mask>>i&1:continue
        L=[];R=[]
        for j,U in enumerate(AB):
           V=U*X
           if not any(V.entries()):
              k=i;choice=[(X,j,0)];break
           W,s=null0(V,p);R.append(s)
           if W.ncols():L.append((X*W,j,0))
        else:
           z=min(R)
           if z>score or (z==score and max(R)>threshold):
              score=z;threshold=max(R);k=i;choice=L+([(X,2,1)]if budget and sz[i]>1 else [])
           if score==X.ncols() and not choice:break
           continue
        break
     if k is None:
        leaf.append((X,sel));return
     key=(mask,budget,tuple(int(x)for x in X.transpose().rref()[0].entries()))
     if key in seen:return
     seen.add(key);C['nodes']+=1
     if not choice:C['zero']+=1;return
     for X1,s,r in choice:dfs(X1,mask^(1<<k),budget-r,sel+[(k,s)])
  dfs(E,(1<<len(A))-1,max_budget,[])
  return leaf,C

def run(file,axis,primes):
   J=json.loads(Path(file).read_text());q=tuple(J['shape']);f=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source'];_,V=exported(f);T=unpack(q,V)
   n0=sum(q[j]*q[(j+1)%3]for j in range(3));n=len(T);Z=fmpq_mat(n*n0,len(J['tangent']))
   for j,A in enumerate(J['tangent']):
    for i,w in A:Z[i,j]=w
   Q=q[axis:]+q[:axis];T0=[a[axis:]+a[:axis]for a in T];D0=[q[j]*q[(j+1)%3]for j in range(3)];O=[0,D0[0],D0[0]+D0[1]]
   J0=[i*n0+O[j]+k for i in range(n)for j in [(axis+s)%3 for s in range(3)]for k in range(D0[j])]
   K=rows(Z,J0);G,N,U,M,V,r0=terms_chart(T0,Q,K);d=V[0].ncols();print('A axis',axis,'groups',len(G),'raw tangent',r0,'group-variation kernel dim',d,flush=True)
   rr,cc=M[0].nrows(),M[0].ncols();dM=[exact_columns(A,rr,cc)for A in V]
   A=[];sz=list(map(len,G))
   for W,V0 in zip(M,dM,strict=True):
       L,R=rankfactor(W);P=null(L.transpose()).transpose();Q0=null(R)
       A.append((fmpq_mat([(P*A).entries()for A in V0]).transpose(),fmpq_mat([(A*Q0).entries()for A in V0]).transpose()))
   Out=[];t=time.perf_counter()
   for prime in primes:
      B=[(convert(L,prime),convert(R,prime))for L,R in A]
      for b in range(5):
         cap=60000;L,C=search(B,sz,d,b,prime,cap)
         W=dict(prime=prime,allowed_mixed=b,counts=C,certificate='found_modular_direction'if L else ('complete_negative'if C['nodes']<cap else 'node_capped'),selector=L[0][1]if L else None,space_dim=L[0][0].ncols()if L else None)
         if L:
            sel=L[0][1];Q=fmpq_mat([x for g,h in sel if h<2 for x in A[g][h].tolist()]);X=null(Q)
            W['rational_fibre_dimension']=X.ncols();W['rational_fibre']=sha(X)
         Out.append(W);print(W,time.perf_counter()-t,flush=True)
         (p/f'F197-MIXED-GROUP-CENSUS-axis{axis}.json').write_text(json.dumps(dict(records=Out,source=J['source'],group_variation_dimension=d,scope='Finite-field obstruction for rank-preserving straight lines with at most k mixed groups upon common-factor freeze. A nonzero rational tangent direction is representable by a primitive integer vector; it reduces to a nonzero direction satisfying all side fit conditions at all non-omitted groups. Modulo success is not a rational witness and rank physics on skipped groups is not imposed.'),indent=2)+chr(10))
         if L or C['nodes']>=cap:break
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 0,list(map(int,sys.argv[3:]))or [251,65521])
