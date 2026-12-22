#!/usr/bin/env python3
'''Exact tangent inventory of the offset alternate 23-term core chart.'''
from pathlib import Path
from fractions import Fraction as Q
import json
from flint import fmpz_mat as IM
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat,primitive,integer
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor


def main():
    p='FMM-A2156-core22-alt4-lift-result-TERNARY-EXACT-0.json';Z=json.load(open(p));F=[[[Q(v)for v in r]for r in t]for t in zip(*(Z[k]for k in 'uvw'))]
    T=json.load(open('FMM-A2156-core22-rational-brent-target.json'));G=[[[Q(v)for v in r]for r in t]for t in zip(*(T[k]for k in 'uvw'))];assert len(F)==23 and len(G)==22 and exact_tensor(F)==exact_tensor(G)
    d=Z['n'];P,I=varidx(F);J,D=jac(F,d,I);V,k=J.nullspace();N=[primitive([int(V[j,i])for j in range(len(I))])for i in range(k)];S=flips(F,I,P);Fl=mat([a for *b,a in S],len(I));fr=Fl.rank();assert all(not x for x in (J*IM(N).transpose()).entries())
    R=[]
    for v in N:
        if mat([*[x[-1]for x in S],v],len(I)).rank()>fr:R.append(v)
    R.sort(key=lambda v:len({x[0]for x,z in zip(I,v)if z}))
    w=[len({x[0]for x,z in zip(I,v)if z})for v in R[:24]];print('23 alternate dims',d,'parameters',len(I),'tangent',k,'flip span',fr,'support',w,flush=True)
    Path('FMM-A2165-actual-alt23-core-Jacobian-result.json').write_text(json.dumps(dict(seed=p,d=d,n=23,jrank=len(I)-k,tangent=k,flip_tangent=fr,variables=I,nonflip_short=R[:24],support=w),separators=(',',':'))+'\n')
if __name__=='__main__':main()
