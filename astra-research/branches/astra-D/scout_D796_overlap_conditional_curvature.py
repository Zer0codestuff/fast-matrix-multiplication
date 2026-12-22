#!/usr/bin/env python3
"""Exact quadratic diagnostic around Strassen^2 by overlapping conditional-gauge arcs."""
from pathlib import Path
src=Path('verify_D795_Jacobian_and_conditional_gauges.py').read_text().split('X=modes')[0]
exec(src)
from collections import defaultdict

S=sp.Matrix([[1,sp.Rational(1,2)],[sp.Rational(1,2),1]])
Si=S.inv()
B=[[sp.Matrix(M(x)) for x in t] for t in B]
K=lambda a,b:sp.trace(a.T*S*b*Si)
norms=[[K(x,x) for x in t] for t in B]
def qa(k,H):
    r=(k+1)%3
    rest=(k+2)%3
    tot=0
    for i,tt in enumerate(B):
        A,B0=tt[k],tt[r]
        U=A*H;V=H*B0
        a1=-2*K(A,U);b1=2*K(B0,V)
        a2=K(U,U)+2*K(A,U*H)
        b2=K(V,V)
        tot+=norms[i][rest]*(norms[i][k]*b2+a1*b1+a2*norms[i][r])
    return sp.factor(tot)
def line(a):
    s=next(x for x in a if x)
    return tuple(x/s for x in a)
def nonzero_rows(a):return next(r for r in a.tolist() if any(r))
def nonzero_cols(a):return next(r for r in a.T.tolist() if any(r))
def ff(q,k,i):
    a=B[i][q]; w=norms[i][q]
    fixed=sp.prod(norms[i])/w
    if q==k: # right factor fixed: H kills its column
        x,y=line(nonzero_cols(B[i][(k+1)%3]))
        basis=[sp.Matrix([[-y,x],[0,0]]),sp.Matrix([[0,0],[-y,x]])]
        assert all(H*B[i][(k+1)%3]==sp.zeros(2) for H in basis)
        d=[-a*H for H in basis]
    else: # left factor fixed: row kills H
        x,y=line(nonzero_rows(B[i][k]))
        basis=[sp.Matrix([[-y,0],[x,0]]),sp.Matrix([[0,-y],[0,x]])]
        assert all(B[i][k]*H==sp.zeros(2) for H in basis)
        d=[H*a for H in basis]
    xa,xb,xc=qa(k,basis[0]),qa(k,basis[1]),qa(k,basis[0]+basis[1])
    C=sp.Matrix([[xa,(xc-xa-xb)/2],[(xc-xa-xb)/2,xb]])
    assert C[0,0]>0 and C.det()>0
    L=sp.Matrix([K(a,z) for z in d])
    leverage=sp.factor((L.T*C.inv()*L)[0]*fixed/w)
    return dict(term=i,key=[str(x),str(y)],range=[str(v) for v in L],Hbasis=[list(map(str,H)) for H in basis],
                quadratic=list(map(str,C)),one_leverage=str(leverage),
                one_leverage_float=float(leverage))
result=[]
for q in range(3):
    for k in [q,(q-1)%3]:
        d=defaultdict(list)
        for i in range(1,7):
            a=ff(q,k,i); d[tuple(a['key'])].append(a)
        for k0, aa in d.items():
            r=sum(sp.Rational(a['one_leverage']) for a in aa)
            result.append(dict(common_updated_leg=q,edge=k,ray=k0,total_leverage=str(r),approximately=float(r),controls=aa))
    print(q,[(x['edge'],x['ray'],x['total_leverage']) for x in result if x['common_updated_leg']==q])
Path('scout-D796-overlap-conditional-curvature.json').write_text(json.dumps(result,indent=2)+'\n')
