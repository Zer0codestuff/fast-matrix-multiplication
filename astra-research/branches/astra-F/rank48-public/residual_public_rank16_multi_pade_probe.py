#!/usr/bin/env python3
'''Modular Hermite/Padé degree census for the rank16 four-axis chart.'''
from pathlib import Path
from fractions import Fraction as F
import sys,json,time,numpy as np
from residual_public_rank16_obstructions import eliminate,mod
D=Path(__file__).resolve().parent
P=1000003

def main(n,o,tag=""):
    stem=n+'_public_rank16_'+tag+'multichart_'
    p=D/(stem+str(o)+'.json');J=json.loads(p.read_text());I=[tuple(v) for v in J['indices']];X={k:i for i,k in enumerate(I)}
    T=np.array([[mod(F(w),P) for w in t] for t in J['series']],dtype=np.int64);T=np.vstack([T,np.zeros((1,384),dtype=np.int64)])
    t0=time.monotonic();ans={};W0={}
    for a,b in [(1,1),(2,1),(1,2),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)]:
        H=[i for i in I if 0<sum(i)<=b];R=[i for i in I if sum(i)>a]
        if len(R)<len(H)+1:continue
        Y=np.array([[X.get(tuple(x-y for x,y in zip(i,j)),len(I)) for j in H] for i in R],dtype=np.int64)
        X0=[X[x] for x in R];stored=[]
        for k in range(384):
            A=T[Y,k].copy();c0=(-T[X0,k:k+1])%P
            r,U,_=eliminate(A,P,c0)
            if np.any(c0[r:]):continue
            v=np.zeros(len(H),dtype=np.int64);v[U]=c0[:r,0]
            stored.append((k,v.tolist(),int(r)))
        print('Pade',a,b,'equations',len(R),'denom variables',len(H),'fits',len(stored),'elapsed',round(time.monotonic()-t0,1),flush=True)
        ans[str((a,b))]=len(stored);W0[str((a,b))]={'symbols':H,'fits':stored}
    (D/(stem+str(o)+'_pade_probe.json')).write_text(json.dumps({'order':o,'prime':P,'counts':ans,'by_degree':W0},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201',int(sys.argv[2]) if len(sys.argv)>2 else 5,sys.argv[3] if len(sys.argv)>3 else '')
