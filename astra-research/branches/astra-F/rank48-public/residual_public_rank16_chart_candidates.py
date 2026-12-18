#!/usr/bin/env python3
'''Identify chart coordinates varying independently on the four rational parameter axes.'''
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import sys,json
from collections import Counter
from residual_public_rank16_obstructions import eliminate,mod
import numpy as np
D=Path(__file__).resolve().parent

def main():
    n='4x4x4_48_201';A=json.loads((D/(n+'_public_rank16_formal_curves_20.json')).read_text())['directions'];S=[[[F(v) for v in x] for x in a['series'][:7]] for a in A]
    m=len(S);count=Counter();ret={}
    for i in range(384):
        E=[a for a in range((i//8)*8,(i//8)*8+8) if a!=i and S[0][0][a]]+[-1]
        for j in E:
            vals=[]
            for k in range(m):
                b0=S[k][0][j] if j>=0 else F(1);a0=S[k][0][i];f=a0/b0
                vv=[row[i]-(f*row[j] if j>=0 else F(0)) for row in S[k][1:]]
                vals.append((vv[0]/b0,any(vv)))
            z=sum(bool(yes)<<i for i,(v,yes) in enumerate(vals));q=sum(bool(v)<<i for i,(v,yes) in enumerate(vals));count[z,q]+=1
            row={'parameter':[i,j],'vary':z,'derivatives':[str(v) for v,e in vals]}
            if q:ret.setdefault(q,[]).append(row)
    for (z,q),k in sorted(count.items()):print('axis activity',z,q,k)
    for q,R in sorted(ret.items()):print('candidate with',q,'n',len(R),'examples',R[:3])
    (D/(n+'_public_rank16_chart_candidates.json')).write_text(json.dumps({str(k):v for k,v in ret.items()},separators=(',',':'))+'\n')
if __name__=='__main__':main()
