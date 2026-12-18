"""Verify extra C10 rank bound witnesses selected via an approximate antichain model."""
from asymmetric_fmm_audit import params,cert
from math import log
from pathlib import Path
import json

def first(c,d,j,m,p,q):
    M,J,G,qgrid,Ga,R=params(c,d,j,m)
    t=p/q;A=2*t*log(J)-6*log(J)-3*log(M);B=t*log(R)-2*log(Ga)
    a=b=1
    for k in range(1,2700):
        b+=(a+2*b-2+c)//c
        a+=(b+2*a-2+c)//c
        if A+k*B-6*d*log(a+b-1)>0:
            return [2*log(J)+k*log(R),c,d,j,m,k,a,b]

if __name__=='__main__':
    out=[]
    for p,q,triples in [(12,5,[(7,4704,64,4),(7,6272,80,4),(7,4704,80,4),(7,6272,96,4),(7,6272,64,4)]),
                        (23,10,[(7,50176,192,3),(7,50176,256,3),(7,50176,160,3),(8,65536,256,3)])]:
        zz=[first(*t,p,q) for t in triples]
        x=cert(min(z for z in zz if z is not None),p,q)
        print({k:v for k,v in x.items() if not k.endswith('_hex')},flush=True)
        out.append(x)
    with (Path(__file__).parent/'C-FMM-10-targeted-audit.json').open('x') as out0:json.dump(out,out0,indent=2);out0.write('\n')
