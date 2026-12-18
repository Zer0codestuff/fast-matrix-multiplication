#!/usr/bin/env python3
'''Rationally reconstruct and certify the four gauge-fixed tangent directions at each public residual scheme.'''
from pathlib import Path
from fractions import Fraction
from itertools import product
import numpy as np
import json,sys,math
D=Path(__file__).resolve().parent
P=2147483647
B=math.isqrt(P//2)

def recon(u):
    if u==0:return Fraction(0)
    x,y=P,int(u);a,b=0,1
    while y>B:
        q=x//y;x,y=y,x-q*y;a,b=b,a-q*b
    assert b and abs(b)<=B and math.gcd(y,b)==1 and (y-b*u)%P==0,(u,y,b)
    return Fraction(y,b)

def chart(n):
    X=json.loads((D/(n+'_residual_8cube.json')).read_text());Z=[[list(map(Fraction,f)) for f in t] for t in X['residual_rational_rank16']]
    cols=[];keys=[];W=[]
    for h,(a,b,c) in enumerate(Z):
        i=next(i for i,v in enumerate(a) if v);j=next(i for i,v in enumerate(b) if v)
        pa=a[i];pb=b[j];G=[[x/pa for x in a],[x/pb for x in b],[x*pa*pb for x in c]];W.append(G)
        for k,t in product(range(3),range(8)):
            if k==0 and t==i or k==1 and t==j:continue
            cols.append([G[(k+1)%3][z[(k+1)%3]]*G[(k+2)%3][z[(k+2)%3]] if z[k]==t else Fraction(0) for z in product(range(8),repeat=3)])
            keys.append((h,k,t))
    return W,cols,keys

def main(names):
    out=[]
    for n in names:
        W,C,Q=chart(n);J=np.array([[q.numerator*pow(q.denominator,-1,P)%P for q in x] for x in C],dtype=np.int64).T.copy()
        rows=np.arange(512);D0=[];k=0
        for i in range(J.shape[1]):
            q=np.nonzero(J[k:,i])[0]
            if not len(q):continue
            j=k+int(q[0]);J[[k,j]]=J[[j,k]];rows[[k,j]]=rows[[j,k]]
            J[k,:]=J[k,:]*pow(int(J[k,i]),-1,P)%P
            for u in range(len(J)):
                if u!=k and J[u,i]:J[u,:]=(J[u,:]-J[u,i]*J[k,:])%P
            D0.append(i);k+=1
        assert k==348;F=sorted(set(range(352))-set(D0));directions=[];T0=[]
        for f in F:
            V=[Fraction(0)]*352;V[f]=Fraction(1)
            for i,j in enumerate(D0):V[j]=recon((-int(J[i,f]))%P)
            d=[(i,x) for i,x in enumerate(V) if x];assert d
            for j in range(512):assert sum(C[i][j]*x for i,x in d)==0,(n,f,j)
            S=sorted({Q[i][0] for i,x in d});print(n,'free',Q[f],'term support',S,'coordinates',len(d),'max denom',max(x.denominator for i,x in d),flush=True)
            T0.append([str(x) for x in V]);directions.append({'free':Q[f],'support':S,'nonzero':[[Q[i],str(x)] for i,x in d]})
        out.append({'name':n,'rank':k,'prime':P,'minor_cols':D0,'minor_rows':rows[:k].tolist(),'free':F,'exact_tangents':T0,'directions':directions,'chart':[[[str(x) for x in g] for g in t] for t in W], 'coordinates':Q})
    (D/'public_rank16_rational_exact_tangents.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical'])
