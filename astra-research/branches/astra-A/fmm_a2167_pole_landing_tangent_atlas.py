#!/usr/bin/env python3
'''Find genuine deformations of the regular width-18 pole landings.'''
from pathlib import Path
from fractions import Fraction as Q
import json
from flint import fmpz_mat as IM
from fmm_a2151_open_core_exact_tangents import varidx,jac,flips,mat,primitive
from fmm_a2158_verify_alternate_r17_and_full_6square import exact_tensor


def main():
 O=[]
 for name in ('minusone','infty'):
    p=f'FMM-A2162-core17-{name}-landing-EXACT.json';Z=json.load(open(p));F=[[[Q(v)for v in r]for r in t]for t in zip(*(Z[k]for k in 'uvw'))]
    T=json.load(open('FMM-A2156-core17-rational-brent-target.json'));G=[[[Q(v)for v in r]for r in t]for t in zip(*(T[k]for k in 'uvw'))];assert len(F)==18 and len(G)==17 and exact_tensor(F)==exact_tensor(G)
    d=Z['n'];P,I=varidx(F);J,D=jac(F,d,I);V,k=J.nullspace();N=[primitive([int(V[j,i])for j in range(len(I))])for i in range(k)];S=flips(F,I,P);Fl=mat([a for *b,a in S],len(I));fr=Fl.rank();assert all(not x for x in (J*IM(N).transpose()).entries())
    R=[]
    for v in N:
        if mat([*[x[-1]for x in S],v],len(I)).rank()>fr:R.append(v)
    R.sort(key=lambda v:len({x[0]for x,z in zip(I,v)if z}))
    w=[len({x[0]for x,z in zip(I,v)if z})for v in R[:24]];print('18 pole',name,'dims',d,'parameters',len(I),'tangent',k,'flip span',fr,'support',w,flush=True)
    O.append(dict(seed=p,d=d,n=18,jrank=len(I)-k,tangent=k,flip_tangent=fr,variables=I,nonflip_short=R[:24],support=w))
 Path('FMM-A2167-width18-pole-landings-Jacobians-result.json').write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main()
