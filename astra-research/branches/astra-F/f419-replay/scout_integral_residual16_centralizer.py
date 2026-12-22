from pathlib import Path
from itertools import product
from fractions import Fraction
import numpy as np
P=Path(__file__).parent
src=(P/'scout_scaled_vertex_lattices_2adic_depth1.py').read_text();scope={'__file__':str(P/'scout_scaled_vertex_lattices_2adic_depth1.py')}
exec(src[:src.index('grand=')],scope)
Z=scope['Z'];val=scope['val']
def solve(A,n):
 A=[[Fraction(x)for x in r]for r in A];P=[];k=0
 for j in range(n):
    q=next((i for i in range(k,len(A))if A[i][j]),None)
    if q is None:continue
    A[k],A[q]=A[q],A[k];x=A[k][j];A[k]=[z/x for z in A[k]]
    for i in range(len(A)):
        if i!=k and A[i][j]:
            c=A[i][j];A[i]=[x-c*y for x,y in zip(A[i],A[k])]
    P.append(j);k+=1
    if k==len(A):break
 H=[]
 for a in range(n):
    if a in P:continue
    z=[0]*n;z[a]=1
    for i,j in enumerate(P):z[j]=-A[i][a]
    H.append(z)
 return P,H
for Q in ((-1,-1,-1),(-1,1,-1),(-1,1,2),(2,1,2)):
 S=[[val(r,tuple(map(Fraction,Q)))[0]for r in s]for s in Z[32:]]
 L=[]
 for a in range(3):
    R=[t[a] for t in S]
    idx=solve(np.array([A.reshape(-1)for A in R]).T.tolist(),16)[0]
    L.append([R[i] for i in idx])
 print(Q,'product', [len(solve([(A@B).reshape(-1).tolist()for A,B in product(L[a],L[(a+1)%3])],16)[0])for a in range(3)])
 M=[]
 for a in range(3):
    for A in L[a]:
        for i,j in product(range(4),repeat=2):
            r=[0]*48
            for k in range(4):
                r[16*a+4*i+k]+=int(A[k,j])
                r[16*((a+1)%3)+4*k+j]-=int(A[i,k])
            M.append(r)
 base=solve(M,48)[1]
 print('centralizer dimension',len(base))
 for z in base:
    print([z[16*i:16*i+16]for i in range(3)])

