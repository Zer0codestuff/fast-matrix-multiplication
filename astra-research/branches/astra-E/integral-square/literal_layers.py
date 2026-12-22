#!/usr/bin/env python3
"""Comparable two-stage, unoptimized arithmetic upper bounds for the exact 24×24 tapes."""
from square import *
from replay import lit_row

def reduced_rows(mat):return [[int(c)for c in v if c]for v in mat]
def lc(mat):return sum(lit_row(v)for v in reduced_rows(mat))
def kronecker_maps(A,B):
 m=B[0].shape[1]
 J=np.eye(m*m,dtype=np.int64).reshape(m*m,m,m);P=[]
 for U,V in zip(A,B,strict=True):
   P.append([(np.einsum('ij,tuv->tiujv',U0,J).reshape(m*m,-1),V.reshape(len(V),m*m))for U0 in U])
 return P

def cost(A,P,d):
 C=[]
 widths=[]
 for a,items in enumerate(P):
    S=np.concatenate([R@W for W,R in items])
    assert np.array_equal(S,A[a].reshape(len(A[a]),d*d))
    if a<2:
       c=sum(lc(W)+lc(R)for W,R in items)
    else:c=sum(lc(R.T)for W,R in items)+lc(np.concatenate([W for W,R in items]).T)
    C.append(c)
 return C

def main():
 D=load();Q,_=source(6,D)
 A,P=expanded((6,6,6),Q,with_maps=True);Z,_=source(2,D);B,_=source(12,D)
 X=kron(Z,B)
 y=dict(d1069_7344=cost(A,P,24),public_7476=cost(X,kronecker_maps(Z,B),24),
        scope='two-stage literal exact integer addition/subtraction upper bounds, no global CSE, fixed physical plans; per A,B,output')
 for k in ('d1069_7344','public_7476'):y[k+'_total']=sum(y[k])
 p=H/'square24-layered-add-count.json';p.write_text(json.dumps(y,indent=2)+'\n');print(y,sh(p))
if __name__=='__main__':main()
