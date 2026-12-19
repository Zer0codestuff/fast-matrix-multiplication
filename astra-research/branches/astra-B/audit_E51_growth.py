"""Gauge-invariant sum of absolute product contributions, exact per output."""
from pathlib import Path
from sys import argv
from fractions import Fraction as F
from math import lcm
from collections import Counter
import gzip,json,sys
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E';sys.path.insert(0,str(E))
from merge_weighted_pairs_exact import load,read

def run(paths):
    details=[]
    for path in paths:
        with gzip.open(path,'rt') as s:
            h,r=load(s);Q=tuple(read(l)for l in s)
        n=h[2]*h[0];den=lcm(*(w.denominator for w,V in Q));Z=[0]*n
        for w,(A,B,C) in Q:
            a=sum(abs(x)for i,x in A);b=sum(abs(x)for i,x in B);z=abs(w.numerator)*(den//w.denominator)*a*b
            for i,w in C:Z[i]+=z*abs(w)
        S=sorted(Z);V=dict(path=path.name,shape=h,rank=r,denominator=den,count=n,minimum=str(F(S[0],den)),median=str(F(S[(n-1)//2],den)),p95=str(F(S[(95*n+99)//100-1],den)),maximum=str(F(S[-1],den)),mean=str(F(sum(Z),den*n)),argmax=[(i%h[0],i//h[0]) for i,v in enumerate(Z) if v==S[-1]],all_coefficients=Z)
        print({k:v if k!='argmax' else v[:12] for k,v in V.items() if k!='all_coefficients'},flush=True);details.append(V)
    W=dict(metric='|C(i,j)| bound for unit-bounded scalar inputs by triangle inequality, sum(abs(weight)*l1(A)*l1(B)*abs(C_ij)); exact over Q; not observed numerical stability or an actual floating rounding bound by itself',forms=details)
    (HERE/'B-E51-EXACT-COEFFICIENT-GROWTH.json').write_text(json.dumps(W,indent=2)+'\n')
if __name__=='__main__':run([Path(p)for p in argv[1:]])
