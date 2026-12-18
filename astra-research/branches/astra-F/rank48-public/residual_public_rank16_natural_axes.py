#!/usr/bin/env python3
'''Four natural coordinates rationalizing their own axis and invariant on the other three exact axes.'''
from pathlib import Path
from fractions import Fraction as F
import json,sys
from residual_public_rank16_reparam_probe import P,u_series,powers_inv,comp,fits
D=Path(__file__).resolve().parent

def main():
    n='4x4x4_48_201';A=json.loads((D/(n+'_public_rank16_formal_curves_20.json')).read_text())['directions'];Y=json.loads((D/(n+'_public_rank16_chart_candidates.json')).read_text())
    out=[]
    for i in range(4):
        H=[t for t in Y[str(1<<i)] if t['vary']==(1<<i)]
        S=[[F(a) for a in v] for v in A[i]['series']];S=list(zip(*S));T=[[a.numerator*pow(a.denominator,-1,P)%P for a in v] for v in S];n0=len(S[0]);one=[1]+[0]*(n0-1)
        V=[];seen=set()
        for h in H:
            j,k=h['parameter'];v=u_series(T[j],one if k<0 else T[k],n0,P)
            if v is None or tuple(v) in seen:continue
            seen.add(tuple(v));G=powers_inv(v,n0,P)
            def check(a,b):
                for t in T:
                    if not fits(comp(t,G,P),a,b):return False
                return True
            if check(2,2):V.append((2,h))
            elif check(4,4):V.append((4,h))
        V.sort(key=lambda t:(t[1]['parameter'][1]>=0,t[0],t[1]['parameter']))
        print('axis',i,'candidates',len(H),'rationalizing',len(V),'best',V[:8],flush=True)
        out.append({'axis':i,'candidates':V})
    (D/(n+'_public_rank16_natural_axes.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
