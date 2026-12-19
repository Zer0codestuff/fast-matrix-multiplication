"""After the forced-factor chart, try another uniform deletion in any ambient mode."""
import sys,argparse
from pathlib import Path
import numpy as np
from itertools import product,combinations
from sympy import Matrix
import json,math
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--tries',type=int,default=5)
P.add_argument('--max-drop',type=int,default=3)
z=P.parse_args()
sys.argv=[__file__,'--out',z.out,'--cases','0','--candidates','unused']
from fmm_Ballard_split_reallocation_unit import make,matrix,cases,solve
from fmm_Ballard_split_reallocation_uniform import mrank,charts
T,R0=make(cases[0][0],2,2)
x=[0,0,1,0,0,0,0]
S0=T[[0,1,3,4,5,6,7]]-np.asarray(x)[:,None,None]*T[2][None,:,:]
def transform(S,R):
    Q=[]
    for j in range(3):
        q=S.shape[j];R0=np.moveaxis(S,j,0).reshape(q,-1)
        E=Matrix(R0.tolist())
        ids=list(E.rref()[1]);X=E[:,ids];I=list(X.T.rref()[1])
        if R==0:
            D=Matrix.eye(q)[I,:]
        elif R==1:
            D=X[I,:].inv()*Matrix.eye(q)[I,:]
        elif R==2:
            cc=[]
            for i in range(q):
                v=Matrix.eye(q)[:,i]
                if v.col_join(Matrix.zeros(0,1)) not in cc and X.row_join(v).rank()==len(ids):
                    if Matrix.hstack(*cc,v).rank()>len(cc):cc.append(v)
            for x in X.columnspace():
                if Matrix.hstack(*cc,x).rank()>len(cc):cc.append(x)
            Y=Matrix.hstack(*cc)
            I=list(Y.T.rref()[1]);D=Y[I,:].inv()*Matrix.eye(q)[I,:]
        den=math.lcm(*[int(v.q) for v in D]);D=D*den
        Q.append(np.array(D.tolist(),dtype=np.int64))
    S=np.einsum('ai,bj,ck,ijk->abc',*Q,S)
    return S,Q
if __name__=='__main__':
 O=[]
 for m in range(3):
    for R in range(3):
        S,Q=transform(np.moveaxis(S0,[0,1,2],[(i-m)%3 for i in range(3)]),R)
        N=S.shape[0]
        if R==0:print('dimensions',m,S.shape,flush=True)
        for k,d in product(range(1,z.max_drop+1),(7,5,3)):
            if k+d>N:continue
            p=(d-1)//2;limit=(10-k)*math.comb(d-1,p)+1
            if limit>min(S.shape[1]*math.comb(d,p),S.shape[2]*math.comb(d,p+1)):continue
            Q0=[];cache={}
            for K,V in charts(N,k,d):
                if V not in cache:cache[V]=mrank(matrix(S,K,V,True,p))
                r=cache[V]
                if r>=limit:
                    Q0.append((r,K,V,int(np.sum(S[list(K)]!=0))))
            if not Q0:continue
            Q0.sort(key=lambda t:(t[3],-t[0],t[1],t[2]))
            for ii,(r,K,V,j) in enumerate(Q0[:z.tries]):
                ops,sz,*rest=solve(*matrix(S,K,V,False,p),seed=204+ii,limit=limit,method=1)
                f=dict(mode=m,gauge=R,rankgoal=limit,k=k,d=d,K=K,V=V,p=p,zero_rank=r,pivots=sz,nonzeros=j)
                print(f,flush=True)
                if sz>=limit:
                    f.update(projections=[P.tolist() for P in Q],certificate=ops,augmented_first_line=x)
                O.append(f);Path(z.out).write_text(json.dumps(O,indent=2))
                if sz>=limit:sys.exit(0)
