#!/usr/bin/env python3
"""Check integrality of entire rank-one tensors in recent primary archives."""
from square import *
from fractions import Fraction
from itertools import product
from math import gcd,lcm
from collections import Counter

def contents(N,D):
    l=lcm(*D)
    return Fraction(gcd(*(n*(l//d)for n,d in zip(N,D,strict=True))),l)
def term_check(rows):
    a=Counter();first=None
    for i,t in enumerate(zip(*rows,strict=True)):
        c=t[0]*t[1]*t[2];a[c.denominator]+=1
        if not first and c.denominator!=1:first=dict(term_zero_based=i,content=str(c),leg_contents=list(map(str,t)))
    return sorted(a.items()),first
def main():
    q=H/'primary-12-rank1038.json';b=json.loads(q.read_text(),parse_float=Fraction);inputs=[]
    assert sh(q)=='c6d2d3fe2b7cf896d8d4f224a3304b4404b3ba90798603d26891a040f01bf7de'
    for k in 'uvw':
      W=[]
      for i in range(1038):
        v=b[f'{k}_sparse'][str(i)];z=list(map(Fraction,v['c']))
        assert len(z)==len(v['i']) and z
        W.append(contents([a.numerator for a in z],[a.denominator for a in z]))
      inputs.append(W)
    c,e=term_check(inputs)
    out=[dict(size=12,rank=1038,source=q.name,sha256=sh(q),contents=c,example=e,
              author_url='https://github.com/avivorly/matmul-explicit-schemes/blob/5409bc96ac7af970e59cacd66c7bc1a17c6e843f/r18/12x12x12-r1038.json')]
    for d,r in [(16,2228),(20,3984),(24,6476)]:
        q=H/f'primary-{d}-rank{r}.npz';z=np.load(q,allow_pickle=False);F=[]
        for k in 'uvw':
            P=z[f'{k}_indptr'];I=z[f'{k}_indices'];N=z[f'{k}_numerators'];D=z[f'{k}_denominators']
            assert len(P)==r+1 and len(I)==len(N)==len(D)==P[-1] and np.all(D>0)
            F.append([contents(N[a:b].tolist(),D[a:b].tolist())for a,b in zip(P[:-1],P[1:],strict=True)])
        c,e=term_check(F)
        out.append(dict(size=d,rank=r,source=q.name,sha256=sh(q),contents=c,example=e,
             author_url=f'https://github.com/khoruzhii/lita/blob/1486ce42b393f689f509ecd79717f8bc98a9d57b/schemes/{d}x{d}x{d}_r{r}.npz'))
    p=H/'recent-public-rational-scope.json';p.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2),sh(p))
if __name__=='__main__':main()
