"""Exact rational overlapping biflag arc reassembly; every face touching O."""
from pathlib import Path
from itertools import product,permutations
from fractions import Fraction as F
from random import Random
import json
from verify_abstract_triangle_packet_ranks import abstract
from certify_E35_opposite_biflag_VWW import AH,CH,FULL,dims

def run():
 J=json.loads(Path('B-E35-OPPOSITE-BIFLAG-MIXED-VWW-EXACT-v3.json').read_bytes())['coefficients'][2]
 K0=[{0:1},{0:-1},{0:-1},{0:1}]
 R=Random(625971);tests=[]
 for m,l in ((1,2),(2,2),(2,3),(2,5),(3,3),(3,5),(4,4)):
    n=m+l;V=range(m);W=range(m,n);ix=[(k,i,j)for k in range(4)for i,j in permutations(range(n),2)]
    T=[]
    for w,L in abstract(n):
        S={ix[i][1] for X in L for i,_ in X}
        if S&set(V):T.append((w,L))
    assert len(T)==16*((n*(n-1)*(n-2)-l*(l-1)*(l-2))//6)
    for it in range(3):
        X=[[[[F(0)for i in range(n)]for j in range(n)]for c in range(4)]for g in range(3)]
        for i,j in permutations(range(n),2):
            B=K0 if i in V and j in V else AH if i in V else CH if j in V else FULL
            for k in range(3):
                P=[F(R.randrange(-7,8),R.randrange(1,9))for q in range(dims(B))]
                for c in range(4):X[k][c][i][j]=sum(v*P[q]for q,v in B[c].items())
        D=[[U[c][i][j]for c,i,j in ix]for U in X]
        def e(U):return U[0]*U[1]*U[2]
        ref=sum(w*e([sum(Z[p]*c for p,c in A)for A,Z in zip(L,D,strict=True)])for w,L in T)
        U=F(0);lam=m+l-1
        for i in V:
            A=[[X[k][0][i][j]+X[k][1][i][j]for k in range(3)]for j in W]
            B=[[X[k][0][j][i]+X[k][2][j][i]for k in range(3)]for j in W]
            A0=[sum(x[k]for x in A)for k in range(3)];B0=[sum(x[k]for x in B)for k in range(3)]
            U0=sum(e([u+v for u,v in zip(A[i0],B[j0],strict=True)])for i0,j0 in permutations(range(l),2))+(m-1)*sum(e(a)+e(b)for a,b in zip(A,B,strict=True))
            U1=lam*sum(e([x+y/lam for x,y in zip(a,B0,strict=True)])+e([x+y/lam for x,y in zip(b,A0,strict=True)])for a,b in zip(A,B,strict=True))
            U1-=sum(e([x+y for x,y in zip(a,b,strict=True)])for a,b in zip(A,B,strict=True))
            U1-=e([x+y for x,y in zip(A0,B0,strict=True)])/lam
            U1+=F(m-1,lam*lam)*(e(A0)+e(B0))
            assert U0==U1;U+=U1
        def v0(a,U,i,j):return sum(F(w)*X[a][2*int(k)if j in V else int(k)][i][j]for k,w in U.items())
        for i,j in permutations(W,2):
            for a,x,y,g,o,h,s in J:
                b,c=(a+1)%3,(a+2)%3
                U+=v0(a,x,i,j)*v0(b,y,i,j)*(sum(v0(c,o,j,k)+v0(c,h,k,i)for k in V)+m*v0(c,s,i,j))
        assert U==ref,(m,l,it,U,ref)
    tests.append(dict(O=m,W=l,old_products=len(T),exact_trials=3))
 J=dict(exact=tests,scope='all faces touching O; O→O nilpotent, O→W image u, W→O kernel u; exact identity on independent rational raw colour values, no inner core')
 Path('B-E35-OPPOSITE-BIFLAG-OVERLAP-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run()
