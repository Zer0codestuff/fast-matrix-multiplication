#!/usr/bin/env python3
"""Check that the smaller published rational witnesses are not termwise integral."""
from core import *
import bz2
from fractions import Fraction
from math import gcd,lcm
from collections import Counter
import itertools

def cnt(row):
    x=[Fraction(t)for t in row if t not in ('0',0,b'0')]
    if not x:return Fraction(0)
    d=lcm(*(v.denominator for v in x));g=gcd(*(int(v*d)for v in x))
    return Fraction(g,d)
def cert(rows,p):
    d=Counter();w=None
    for i,rs in enumerate(zip(*rows,strict=True)):
        c=[cnt(row)for row in rs]
        x=c[0]*c[1]*c[2]
        d[x.denominator]+=1
        if not w and x.denominator>1:w=dict(product_index=i,leg_contents=[str(v)for v in c],dyad_gcd_content=str(x))
    return dict(file=p.name,sha=sh(p),terms_by_content_denominator=sorted(d.items()),first_nonintegral=w)

def mats(p):
    t=bz2.open(p,'rt').read();out=[]
    for a,b,raw in re.findall(r'Matrix\((\d+),\s*(\d+),\s*(\[\[.*?\]\])\s*\)',t,flags=re.S):
        L=[r.replace(' ','').split(',')for r in re.findall(r'\[([^\[\]]+)\]',raw)]
        assert len(L)==int(a) and all(len(v)==int(b)for v in L);out.append(L)
    assert len(out)==3
    return [out[0],out[1],list(map(list,zip(*out[2])))]
def main():
    lib=HERE.parents[3]/'.local/ref/FastMatrixMultiplication/schemes/results/Q'
    out=[]
    for nm in ['8x16x16_m1230_Q.json','12x16x16_m1815_Q.json']:
        p=lib/nm;j=json.loads(p.read_bytes(),parse_float=Fraction);out.append(cert([j[k]for k in 'uvw'],p))
    for p in (HERE/'public-16x16x20-LRP.mpl.bz2',HERE/'public-20x20x20-LRP.mpl.bz2'):
        out.append(cert(mats(p),p))
    o=HERE/'published-rational-scope.json';o.write_text(json.dumps(out,indent=2)+'\n');print(out,sh(o))
if __name__=='__main__':main()
