"""Verify fixed square minors by direct Gaussian elimination over Q(s)[Laurent 11]; no search/packed terms."""
from pathlib import Path
import math,itertools as it,collections as co,json
from fractions import Fraction as Q
from sympy.polys.fields import field
from sympy.polys.domains import QQ
from fmm_a1251_verify_newton_certificates_independent import expanded
K,s=field('s',QQ)
S=s.numer
Z=(0,)*11
def aa(A,B,c=1):
    for e,v in B.items():
        w=A.get(e,K.zero)+v*c
        if w:A[e]=w
        else:A.pop(e,None)
def mm(A,B):
    C={}
    for e,v in A.items():
        for f,w in B.items():
            k=tuple(x+y for x,y in zip(e,f));c=C.get(k,K.zero)+v*w
            if c:C[k]=c
            else:C.pop(k,None)
    return C
def Prod(A,B):
    R=co.defaultdict(dict)
    for (i,U),(j,V)in it.product(A.items(),B.items()):
        if i%6==j//6:aa(R[i//6*6+j%6],mm(U,V))
    return {i:P for i,P in R.items()if P}
def input_banks(ctr):
    X=expanded(ctr); floors={}
    if ctr is not None:
        for i,h,k,e in X:
            floors[i,h]=min(floors.get((i,h),100),e[6])
    U=[[co.defaultdict(dict)for _ in range(3)]for _ in range(153)]
    for (i,h,k,e),c in X.items():
        y=e[6]
        if ctr is not None:
            if y!=floors[i,h]:continue
            y=0
        T=U[i][h][k];v=e[:6]+e[7:]
        aa(T,{v:K(c)*s**y})
    return U
def invert(P,mode):
    assert len(P)==1
    ((e,v),)=P.items()
    a=v.numer;b=v.denom
    for A in (a,b):
        for k in (-1,1):
            while A.degree() and not (z:=A.div(S-k))[1]:A=z[0]
        if mode=='ordnz':
            while A.degree() and not (z:=A.div(S))[1]:A=z[0]
        assert A.degree()==0,(A,P)
    return {tuple(-x for x in e):1/v}
def verify(spec):
    h=spec['axis'];mode=spec['mode'];d=spec['datatype']
    A=spec['data']['pivots'];w=len(spec.get('grids',[])) if 'grids' in spec else (153 if d=='pair'else 36)
    assert len(A)==w and not spec['data']['residual']
    J=[i for i,j,z in A];I=[j for i,j,z in A]
    assert len(set(J))==len(set(I))==w
    F=input_banks({'ord':None,'ordnz':None,'zero':0,'one':1}[mode])
    M=co.defaultdict(dict)
    for j in I:
        if d=='pair':
            a,b=spec['grids'][j] if 'grids' in spec else (j,j)
            U,V=F[a][(h+1)%3],F[b][(h+2)%3]
            for k in J:
                x,y=divmod(k,36)
                if x in U and y in V:M[k][j]=mm(U[x],V[y])
        else:
            Y={7*i:{Z:K.one}for i in range(6)}if j==153 else Prod(Prod(F[j][h],F[j][(h+1)%3]),F[j][(h+2)%3])
            for k in J:
                if k in Y:M[k][j]=Y[k]
    for i,j,_ in A:
        V=M.pop(i);x=V.pop(j);ix=invert(x,mode)
        for k,C in M.items():
            if j in C:
                c=mm(C.pop(j),ix)
                for l,P in V.items():
                    W=C.setdefault(l,{})
                    aa(W,mm(c,P),-1)
                    if not W:C.pop(l,None)
    assert not M
    print(mode,d,h,w,flush=True)
def main():
    H=json.loads(Path('FMM-A1266-universal-same-bank-grid-pivots-result.json').read_text())
    for z in H:verify(dict(z,datatype='pair'))
if __name__=='__main__':main()
