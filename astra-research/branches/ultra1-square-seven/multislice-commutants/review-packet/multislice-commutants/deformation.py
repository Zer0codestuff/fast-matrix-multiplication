#!/usr/bin/env python3
"""A nonconstant scalar deformation of the clock with its full simultaneous refund."""
from itertools import product
from pathlib import Path
import sys,json
H=Path(__file__).resolve().parent
from compile_multislice import (eye,zero,mul,cols,inv,add,scale,p_multiply,p_inverse,
                   tensor_matrix,unit,ray_chart,paid_matrix)

def lift_scalar(x,A):return [scale(c,A) for c in x]
def lin(A,B):return [add(u,v) for u,v in zip(A,B)]

def dyad(a,b):return [a[i]*b[j] for i,j in product(range(2),repeat=2)]

def make(M,d,p):
    T=paid_matrix(M,d);s=d*p
    Y=tensor_matrix(eye(p),T['Y']);X=eye(s)
    a,b,w=ray_chart(M)
    aa=[[0,0] for _ in range(6)];bb=[[0,0] for _ in range(6)]
    aa[4]=[1,0];bb[5]=[0,1]
    bank=cols([dyad(a[i],b[i]) for i in range(4)])
    invbank=inv(bank)
    V=[cols([dyad(a[i],b[i]) for i in (4,5)]),
       cols([[u+v for u,v in zip(dyad(aa[i],b[i]),dyad(a[i],bb[i]))] for i in (4,5)])]
    U=[scale(-1,mul(invbank,F)) for F in V]
    D=[[add(X,Y,*U[0][i]),add(X,Y,*U[1][i])] for i in range(4)]+[[X,zero(s)],[Y,zero(s)]]
    old_linear=[x+y for x,y in U[1]]+[0,0]
    assert U[0][0]==[-2,-M] and U[1][0]!=[0,0]
    I,J,H0=(2,3),(0,1),(4,5)
    Ai=inv(cols([a[i] for i in I]));Bi=inv(cols([b[i] for i in J]))
    alpha=[mul(Ai,cols([A[k] for k in H0])) for A in (a,aa)]
    beta=[mul(Bi,cols([B[k] for k in H0])) for B in (b,bb)]
    Di=[p_inverse(u) for u in D]
    L={};R={}
    for l,k in enumerate(H0):
        L[l,k]=Di[k];R[l,k]=[eye(s),zero(s)]
        for t,j in enumerate(J):
            z=[-B[t][l] for B in beta]
            L[l,j]=p_multiply(lift_scalar(z,eye(s)),Di[j])
        for t,i in enumerate(I):
            z=[-A[t][l] for A in alpha]
            R[l,i]=p_multiply(lift_scalar(z,eye(s)),p_multiply(Di[i],D[k]))
    tensors=[]
    W=[eye(d)]
    for j in range(1,d):W.append(mul(W[-1],T['Y']))
    targets=[tensor_matrix(unit(p,i,j),F) for i,j in product(range(p),repeat=2) for F in W]
    pay=[[[mul(u,S) for u in F] for S in targets] for F in D]
    for k,i,j in product(range(6),range(s),range(s)):
        x=[[h*s+i,e,V[k][h]] for e,V in enumerate((a,aa)) for h in range(2) if V[k][h]]
        y=[[h*s+j,e,V[k][h]] for e,V in enumerate((b,bb)) for h in range(2) if V[k][h]]
        for h,v in product(range(2),range(s)):
            if (h,k) in L:x += [[2*s+h*s+v,z+1,L[h,k][z][v][i]] for z in range(2) if L[h,k][z][v][i]]
            if (h,k) in R:y += [[2*s+h*s+v,z+1,R[h,k][z][j][v]] for z in range(2) if R[h,k][z][j][v]]
        o=[[i*s+j,0,w[k]]]
        if old_linear[k]:o.append([i*s+j,1,old_linear[k]])
        for t,z in product(range(len(targets)),range(2)):
            f=pay[k][t][z][i][j]
            if f:o.append([s*s+t,z-2,f])
        tensors.append([x,y,o])
    m=dict(kind='clock-centralizer',M=M,d=d,p=p,polynomial=T['polynomial'],
           nonconstant_old_scalar_chart=True,first_selector_relation=U)
    return dict(s=s,free_block_count=2,dims=[4*s,4*s,s*s+len(targets)],native_shape=[s,2,s],
                old_gates=6,scalar_terms=len(tensors),gates=tensors,metadata=m,
                old_left=a,old_right=b,old_output=w,block_weights=D)

def main():
    F=make(17,4,2)
    (H/'clock17-s8-deformed.json').write_text(json.dumps(F,separators=(',',':'))+'\n')
    print({'deformed_chart':F['metadata']['first_selector_relation'],'source_microproducts':F['scalar_terms']},flush=True)
if __name__=='__main__':main()
