#!/usr/bin/env python3
'''Gauge-fixed Jacobian rank of the existing exact rational rank16 residual schemes.'''
from pathlib import Path
from fractions import Fraction
from itertools import product
import numpy as np
import json,sys
D=Path(__file__).resolve().parent

def main(names):
    report=[]
    for name in names:
        X=json.loads((D/(name+'_residual_8cube.json')).read_text());Z=[[list(map(Fraction,f)) for f in t] for t in X['residual_rational_rank16']]
        assert len(Z)==16
        cols=[];keys=[];W=[]
        for h,(a,b,c) in enumerate(Z):
            i=next(i for i,v in enumerate(a) if v);j=next(j for j,v in enumerate(b) if v)
            ap=a[i];bp=b[j];a=[x/ap for x in a];b=[x/bp for x in b];c=[x*ap*bp for x in c]
            W.append([a,b,c]);G=[a,b,c]
            for k,t in product(range(3),range(8)):
                if (k==0 and t==i) or (k==1 and t==j):continue
                cols.append([G[(k+1)%3][z[(k+1)%3]]*G[(k+2)%3][z[(k+2)%3]] if z[k]==t else Fraction(0) for z in product(range(8),repeat=3)])
                keys.append((h,k,t))
        assert [sum(a[i]*b[j]*c[k] for a,b,c in W) for i,j,k in product(range(8),repeat=3)]==list(map(Fraction,X['residual']))
        assert len(cols)==352
        ans=[];pivotrows=[]
        for p in (101,1009,65521):
            A=np.array([[int(q.numerator)*pow(int(q.denominator),-1,p)%p for q in t] for t in cols],dtype=np.int64).T.copy()
            ids=np.arange(A.shape[0]);r=0;piv=[]
            for j in range(A.shape[1]):
                k=np.nonzero(A[r:,j])[0]
                if not len(k):continue
                k=r+int(k[0]); A[[k,r]]=A[[r,k]];ids[[k,r]]=ids[[r,k]]
                A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,p)%p
                if r+1<A.shape[0]:A[r+1:,j:]=(A[r+1:,j:]- A[r+1:,j:j+1]*A[r:r+1,j:])%p
                piv.append(j);r+=1
            ans.append((p,r));pivotrows.append([p,ids[:r].tolist(),piv]);print(name,'prime',p,'rank',r,'kernel dimension upper bound',352-r,flush=True)
        t={'name':name,'verified_rational_rank16':True,'variables':keys,'modular_jacobian_ranks':ans,'minor_witnesses':pivotrows};report.append(t)
    (D/'public_rank16_rational_jacobian_audit.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1:] or ['4x4x4_48_201','4x4x4_48_canonical'])
