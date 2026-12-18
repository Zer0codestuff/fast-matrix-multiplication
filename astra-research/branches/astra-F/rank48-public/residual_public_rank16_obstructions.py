#!/usr/bin/env python3
'''Quadratic obstructions and global tensor stabilizer tests at the public rational rank16 schemes.'''
from residual_public_rank16_exact_tangents import chart, recon, D
from fractions import Fraction
from itertools import product,combinations_with_replacement
import numpy as np
import sys,json

def mod(a,p):return a.numerator*pow(a.denominator,-1,p)%p

def eliminate(A,p,aug=None):
    n,m=A.shape;k=0;Q=[];R=np.arange(n)
    for i in range(m):
        u=np.nonzero(A[k:,i])[0]
        if not len(u):continue
        j=k+int(u[0]);A[[k,j]]=A[[j,k]];R[[k,j]]=R[[j,k]]
        v=pow(int(A[k,i]),-1,p);A[k,:]=A[k,:]*v%p
        if aug is not None:aug[[k,j]]=aug[[j,k]];aug[k,:]=aug[k,:]*v%p
        col=A[:,i:i+1].copy();col[k,0]=0
        A[:,:]=(A-col*A[k:k+1,:])%p
        if aug is not None:aug[:,:]=(aug-col*aug[k:k+1,:])%p
        k+=1;Q.append(i)
        if k==n:break
    return k,Q,R

def pure(X,Y,Z,p):return ((X[:,None,None]*Y[None,:,None])%p*Z[None,None,:])%p

def main(names):
    F=json.loads((D/'public_rank16_rational_exact_tangents.json').read_text());result=[]
    for n in names:
        f=next(x for x in F if x['name']==n);W,C,K=chart(n);V=[[Fraction(x) for x in v] for v in f['exact_tangents']];out=[]
        for p in (1009,65521):
            X=np.array([[[mod(v,p) for v in f] for f in t] for t in W],dtype=np.int64)
            T=np.zeros((4,16,3,8),dtype=np.int64)
            for i,L in enumerate(V):
                for (j,m,k),q in zip(K,L):T[i,j,m,k]=mod(q,p)
            J=np.array([[mod(a,p) for a in v] for v in C],dtype=np.int64).T.copy()
            RHS=np.zeros((512,10),dtype=np.int64);pairs=list(combinations_with_replacement(range(4),2))
            for l,(i,j) in enumerate(pairs):
                R=np.zeros((8,8,8),dtype=np.int64)
                for k in range(16):
                    for d,e in ((0,1),(0,2),(1,2)):
                        G=X[k].copy();G[d]=T[i,k,d];G[e]=T[j,k,e];R=(R+pure(*G,p))%p
                        if i!=j:
                            G[d]=T[j,k,d];G[e]=T[i,k,e];R=(R+pure(*G,p))%p
                RHS[:,l]=R.reshape(512)
            q,U,R=eliminate(J,p,RHS);assert q==348
            ob,_,_=eliminate(RHS[q:,:].copy(),p)
            # Test global Lie stabilizer images in gauge chart.  In each mode: common GL(8) generator plus two per-term scalings.
            A=np.zeros((384,224),dtype=np.int64);W0=np.zeros((384,4),dtype=np.int64)
            for h,m,u in product(range(16),range(3),range(8)):
                k=(3*h+m)*8+u;A[k,64*m+8*u:64*m+8*(u+1)]=X[h,m]
                if m<2:A[k,192+2*h+m]=-X[h,m,u]
                else:A[k,192+2*h:192+2*h+2]=X[h,m,u]
                W0[k,:]=T[:,h,m,u]
            rr,_,_=eliminate(A,p,W0);oq,_,_=eliminate(W0[rr:,:].copy(),p)
            out.append({'prime':p,'quadratic_obstruction_rank':ob,'global_lie_image_codimension':oq,'lie_linear_rank':rr,'quadratic':RHS[q:,:].tolist(),'pairs':pairs})
            print(n,'p',p,'quadratic quotient rank',ob,'codimension global Lie image',oq,flush=True)
        result.append({'name':n,'tests':out})
    (D/'public_rank16_rational_obstructions.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical'])
